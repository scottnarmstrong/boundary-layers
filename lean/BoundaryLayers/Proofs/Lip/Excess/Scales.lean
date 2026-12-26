/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Iteration
public import BoundaryLayers.Statements.Cell.Correctors
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import BoundaryLayers.Proofs.Lip.Affine.Fits
import BoundaryLayers.Proofs.Lip.Affine.Recurrence
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! Finite centered iteration, SLN L9834–9856 and L9886–9905.
PROOF §2.3 stops at the last admissible comparison scale. -/

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

namespace LipExcessStep

public theorem capMemLp {D : Set (Point d)} {p : Point d} {r : ℝ} {u : Field d m}
    (hD : IsOpen D) (hu : SmoothNear (closure (lipCap D p r)) u) :
    MemLp u 2 (volume.restrict (lipCap D p r)) := by
  have : IsFiniteMeasure (volume.restrict (lipCap D p r)) :=
    isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
  obtain ⟨U, _, hU, hu⟩ := hu
  have hK := (isCompact_closedBall p r).of_isClosed_subset isClosed_closure
    (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall : lipCap D p r ⊆ _)
      Metric.isClosed_closedBall)
  have hc := hu.continuousOn.mono hU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  have hS := (hD.inter Metric.isOpen_ball).measurableSet (s := lipCap D p r)
  exact MemLp.of_bound ((hc.mono subset_closure).aestronglyMeasurable hS) C
    ((ae_restrict_mem hS).mono fun x hx => hC x (subset_closure hx))

public theorem capNormRestrict {D : Set (Point d)} {p : Point d} {a b : ℝ} {u : Field d m}
    (hab : a ≤ b) (hu : MemLp u 2 (volume.restrict (lipCap D p b))) :
    normLp 2 (volume.restrict (lipCap D p a)) u ≤ normLp 2 (volume.restrict (lipCap D p b)) u := by
  have hμ : volume.restrict (lipCap D p a) ≤ volume.restrict (lipCap D p b) :=
    Measure.restrict_mono (inter_subset_inter_right _ (Metric.ball_subset_ball hab)) le_rfl
  simpa only [normLp, show exponent 2 = 2 by norm_num [exponent], ← toReal_eLpNorm] using
    ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_measure u hμ)

public theorem capPointwiseNorm {D : Set (Point d)} {p : Point d} {r V B : ℝ} {u : Field d m}
    (hD : IsOpen D) (hV : 0 ≤ V) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hvol : volume (lipCap D p r) ≤ ENNReal.ofReal (V * r ^ d))
    (hu : MemLp u 2 (volume.restrict (lipCap D p r)))
    (hpt : ∀ x ∈ lipCap D p r, ‖u x‖ ≤ B) :
    normLp 2 (volume.restrict (lipCap D p r)) u ≤
      V ^ (1 / 2 : ℝ) * r ^ ((d : ℝ) / 2) * B := by
  have ha := (ae_restrict_mem (μ := volume) (hD.inter Metric.isOpen_ball).measurableSet).mono hpt
  have h := eLpNorm_le_of_ae_bound (p := 2) hu.aestronglyMeasurable ha
  rw [Measure.restrict_apply_univ, show (2 : ℝ≥0∞).toReal⁻¹ = 1 / 2 by norm_num] at h
  have hh := h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hvol (by norm_num)) le_rfl)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)] at hh
  have ht := ENNReal.toReal_le_of_le_ofReal (by positivity) hh
  rw [Real.mul_rpow hV (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr,
    show (d : ℝ) * (1 / 2) = d / 2 by ring] at ht
  simpa only [normLp, show exponent 2 = 2 by norm_num [exponent], ← toReal_eLpNorm] using ht

/-- Sum the comparison and curvature errors after the Taylor coefficient is fixed. -/
public theorem combineErrors {X Y B F δ s D P Q J K C : ℝ}
    (hX : 0 ≤ X) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hF : 0 ≤ F)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hhalf : Q ≤ 1 / 2) (hD : D ≤ K * (s * (X+B) + F))
    (hY : Y ≤ P*D + Q*(X+D+F+J*B*δ))
    (hC : (P+Q)*K + Q*(1+J) ≤ C) :
    Y ≤ X/2 + C*(s+δ)*(X+B) + C*F := by
  have hT : 0 ≤ P+Q := add_nonneg hP hQ
  have h₁ := mul_le_mul_of_nonneg_right hhalf hX
  have h₂ := mul_le_mul_of_nonneg_left hD hT
  have h₃ := mul_le_mul_of_nonneg_right hC (mul_nonneg (add_nonneg hs hδ) (add_nonneg hX hB))
  have h₄ := mul_le_mul_of_nonneg_right hC hF
  have h₅ := mul_nonneg (mul_nonneg hT hK) (mul_nonneg hδ (add_nonneg hX hB))
  have h₆ := mul_nonneg (mul_nonneg hQ hJ) (mul_nonneg hδ hX)
  have h₇ := mul_nonneg (mul_nonneg hQ hJ) (mul_nonneg hs (add_nonneg hX hB))
  have h₈ := mul_nonneg hQ (mul_nonneg (add_nonneg hs hδ) (add_nonneg hX hB))
  have h₉ := mul_nonneg (mul_nonneg hQ hJ) hF
  linarith only [hY, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]

public theorem taylorQuadratic {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set V} {w : V → W}
    {p x : V} {K : ℝ} (hS : Convex ℝ S) (hp : p ∈ S) (hx : x ∈ S)
    (hw : ∀ y ∈ S, ContDiffAt ℝ 2 w y)
    (hK : ∀ y ∈ S, ‖iteratedFDeriv ℝ 2 w y‖ ≤ K) :
    ‖w x - w p - fderiv ℝ w p (x - p)‖ ≤ K * ‖x - p‖ ^ 2 := by
  have hK₀ := (norm_nonneg _).trans (hK p hp)
  have hd (y) (hy : y ∈ S) :
      ‖fderiv ℝ w y - fderiv ℝ w p‖ ≤ K * ‖y - p‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hS hp hy
    · exact fun z hz => ((hw z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    · intro z hz
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hK z hz
  let T := S ∩ Metric.closedBall p ‖x - p‖
  have hpT : p ∈ T := ⟨hp, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hxT : x ∈ T := ⟨hx, by simp [dist_eq_norm]⟩
  rw [pow_two, ← mul_assoc]
  refine Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (hw y hy.1).differentiableAt (by norm_num)) ?_
    (hS.inter (convex_closedBall _ _)) hpT hxT
  intro y hy
  exact (hd y hy.1).trans (mul_le_mul_of_nonneg_left
    (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy.2) hK₀)

@[expose] public def affineField (p : Point d) (c : Value m) (B : Point d →L[ℝ] Value m) :
    Field d m := fun x => c + B (x - p)
public theorem affineField_deriv (p : Point d) (c : Value m)
    (B : Point d →L[ℝ] Value m) (x : Point d) :
    HasFDerivAt (affineField p c B) B x := by
  have h := ((B.hasFDerivAt (x := x)).sub_const (B p)).const_add c
  change HasFDerivAt (fun y => c + B (y - p)) B x
  simpa only [map_sub] using h

public theorem taylorCapNorm {D : Set (Point d)} {p : Point d} {b V M : ℝ}
    {v : Field d m} {B : Point d →L[ℝ] Value m} {c : Value m}
    (ho : IsOpen D) (hconv : Convex ℝ D) (hp : p ∈ closure D) (hb : 0 < b)
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hvol : volume (lipCap D p b) ≤ ENNReal.ofReal (V * b ^ d))
    (hv : DifferentiableAt ℝ v p) (hw : SmoothNear (closure (lipCap D p b)) (v - affineField p c B))
    (hmem : MemLp (v - affineField p (v p) (fderiv ℝ v p)) 2 (volume.restrict (lipCap D p b)))
    (hHess : ∀ y ∈ closure D ∩ Metric.ball p b,
      ‖iteratedFDeriv ℝ 2 (v - affineField p c B) y‖ ≤ M) :
    b ^ (-(1 + (d : ℝ) / 2)) * normLp 2 (volume.restrict (lipCap D p b))
      (v - affineField p (v p) (fderiv ℝ v p)) ≤ V ^ (1 / 2 : ℝ) * M * b := by
  let w := v - affineField p c B
  let I := closure D ∩ Metric.ball p b
  have hI : Convex ℝ I := hconv.closure.inter (convex_ball _ _)
  have hpI : p ∈ I := ⟨hp, Metric.mem_ball_self hb⟩
  obtain ⟨U, hU, hsub, hUd⟩ := hw
  have hd (x : Point d) (hx : x ∈ I) : ContDiffAt ℝ 2 w x :=
    (hUd.contDiffAt (hU.mem_nhds (hsub (Metric.isOpen_ball.closure_inter hx)))).of_le (by simp)
  have hwp : fderiv ℝ w p = fderiv ℝ v p - B :=
    (hv.hasFDerivAt.sub (affineField_deriv p c B p)).fderiv
  have hpt (x : Point d) (hx : x ∈ lipCap D p b) :
      ‖(v - affineField p (v p) (fderiv ℝ v p)) x‖ ≤ M * b ^ 2 := by
    have he : (v - affineField p (v p) (fderiv ℝ v p)) x =
        w x - w p - fderiv ℝ w p (x - p) := by
      rw [hwp]
      change v x - (v p + fderiv ℝ v p (x - p)) =
        v x - (c + B (x - p)) - (v p - (c + B (p - p))) -
          (fderiv ℝ v p (x - p) - B (x - p))
      simp only [sub_self, map_zero, add_zero]
      abel
    rw [he]
    have hx' : ‖x - p‖ ≤ b := by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hx.2).le
    exact (taylorQuadratic hI hpI ⟨subset_closure hx.1, hx.2⟩ hd hHess).trans
      (mul_le_mul_of_nonneg_left (by gcongr) hM)
  refine (mul_le_mul_of_nonneg_left
    (capPointwiseNorm ho hV (by positivity) hb.le hvol hmem hpt) (by positivity)).trans_eq ?_
  have hpow : b ^ (-(1 + (d : ℝ) / 2)) * b ^ ((d : ℝ) / 2) * b ^ (2 : ℝ) = b := by
    rw [← Real.rpow_add hb, ← Real.rpow_add hb, show -(1 + (d : ℝ) / 2) + d/2 + 2 = 1 by ring,
      Real.rpow_one]
  rw [← Real.rpow_natCast]
  push_cast
  calc
    _ = V ^ (1 / 2 : ℝ) * M * (b ^ (-(1 + (d : ℝ) / 2)) * b ^ ((d : ℝ) / 2) * b ^ (2 : ℝ)) := by ring
    _ = _ := by rw [hpow]

end LipExcessStep

private theorem geometricBound {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, q ^ j) ≤ (1 - q)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hq hq']
  exact (summable_geometric_of_lt_one hq hq').sum_le_tsum _ (fun j _ => by positivity)

private theorem stopScale {θ r t ε : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hε : 0 < ε) (hεt : ε ≤ t) (htr : t ≤ r) :
    let R := fun j : ℕ => θ ^ j * r
    ∃ N : ℕ, t ≤ R N ∧ R N ≤ (2 / θ) * t ∧ ∀ j < N, ε ≤ R j / 2 := by
  intro R
  have ht := hε.trans_le hεt
  have hr := ht.trans_le htr
  have hex : ∃ j : ℕ, R (j + 1) < max t (2 * ε) := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos ht hr) hθ₁
    refine ⟨k, ((mul_le_mul_of_nonneg_right ?_ hr.le).trans_lt
      ((lt_div_iff₀ hr).1 hk)).trans_le (le_max_left ..)⟩
    exact pow_le_pow_of_le_one hθ.le hθ₁.le (by omega)
  let N := Nat.find hex
  have hR (j : ℕ) : R (j + 1) = θ * R j := by dsimp [R]; rw [pow_succ]; ring
  have hN := Nat.find_spec hex
  change R (N + 1) < _ at hN
  refine ⟨N, ?_, ?_, ?_⟩
  · cases hN' : N with
    | zero => simpa [R] using htr
    | succ j =>
      exact (le_max_left ..).trans (le_of_not_gt (Nat.find_min hex (show j < N by omega)))
  · rw [hR] at hN
    have hmax : max t (2 * ε) ≤ 2 * t := max_le (by linarith) (by linarith)
    have hh : R N ≤ (2 * t) / θ := (le_div_iff₀ hθ).2 (by linarith)
    convert hh using 1
    ring 
  · intro j hj
    have hj' := le_of_not_gt (Nat.find_min hex hj)
    have hle : R (j + 1) ≤ R j := by
      rw [hR]
      exact mul_le_of_le_one_left (by dsimp [R]; positivity) hθ₁.le
    linarith [(le_max_right t _).trans (hj'.trans hle)]

private theorem reverseErrors {θ r ε : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) (hr : 0 < r)
    (_hε : 0 ≤ ε) (N : ℕ) (hN : ε ≤ θ ^ N * r) :
    (∑ j ∈ Finset.range N, Real.sqrt (ε / (θ ^ j * r))) ≤ (1 - Real.sqrt θ)⁻¹ := by
  rw [← Finset.sum_range_reflect (fun j => Real.sqrt (ε / (θ ^ j * r))) N]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (geometricBound (Real.sqrt_nonneg _)
    (by simpa using Real.sqrt_lt_sqrt hθ.le hθ₁) N)
  have hj' := Finset.mem_range.mp hj
  let i := N - 1 - j
  have hi : i + (j + 1) = N := by dsimp [i]; omega
  have hpow : θ ^ N * r = (θ ^ i * r) * θ ^ (j + 1) := by rw [← hi, pow_add]; ring
  have hi' : 0 < θ ^ i * r := by positivity
  have hquot : ε / (θ ^ i * r) ≤ θ ^ (j + 1) :=
    (div_le_iff₀ hi').2 (by rwa [mul_comm, ← hpow])
  exact (Real.sqrt_le_sqrt hquot).trans (by
    have hs : Real.sqrt θ ≤ 1 := by simpa using Real.sqrt_le_sqrt hθ₁.le
    have he : Real.sqrt (θ ^ (j + 1)) = Real.sqrt θ ^ (j + 1) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (j + 1), pow_mul, Real.sq_sqrt hθ.le]
    rw [he]
    exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) hs (by omega))

public theorem LipCenteredOscillation.from_step (hstep : LipExcessStep.Stmt) (hcells : CellHasCells.Stmt) :
    LipCenteredOscillation.Stmt := by
  intro d Ω hd m ell M hell hM
  obtain ⟨θ, K, hθ, hθs, hK, hstep⟩ := hstep Ω hd m ell M hell hM
  have hθ₁ : θ < 1 := by linarith
  obtain ⟨_, _, V, hV, hvol⟩ := DomainCapVolume.proof Ω hd
  obtain ⟨A₀, hA₀, haff⟩ := LipAffineNorm.proof Ω hd
  let α : ℝ := (d : ℝ) / 2
  let β : ℝ := 1 + α
  let E := K * ((1 - Real.sqrt θ)⁻¹ + (1 - θ)⁻¹)
  let G := K * (1 - θ)⁻¹
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hE : 0 ≤ E := by
    have hθs : Real.sqrt θ < 1 := by simpa using Real.sqrt_lt_sqrt hθ.le hθ₁
    dsimp [E]
    positivity
  obtain ⟨J, hJ, hiter⟩ := LipFiniteIteration.proof K E hK.le hE
  let L := (2 / θ) ^ β + V ^ (1 / 2 : ℝ)
  let C := L * J * (1 + 2 * A₀ + G)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro A hA hAs hAb D n hD bc p r t ε f u hr hp hε hεt htr hu c hc
  have ht : 0 < t := hε.trans_le hεt
  have hpc : p ∈ closure D := by
    rcases hp with hp | ⟨_, hp⟩
    · exact hp.1
    · exact subset_closure (hp (Metric.mem_ball_self hr.1))
  obtain ⟨ho, _, _, _, _, _⟩ := DomainClassBasic.proof Ω D n hd hD
  obtain ⟨χ, χstar, H, hCH, _⟩ := hcells d m ell A hA hAs
  let R := fun j : ℕ => θ ^ j * r
  have hRpos (j : ℕ) : 0 < R j := mul_pos (pow_pos hθ _) hr.1
  have hRle (j : ℕ) : R j ≤ r := mul_le_of_le_one_left hr.1.le (pow_le_one₀ hθ.le hθ₁.le)
  have hRj (j : ℕ) : R (j + 1) = θ * R j := by dsimp [R]; rw [pow_succ]; ring
  have hRad (s : ℝ) (hs : 0 < s) (hsr : s ≤ r) : LipRadius D s :=
    ⟨hs, hr.2.imp_left (fun h => hsr.trans h)⟩
  have hmu (s : ℝ) (hsr : s ≤ r) :
      volume.restrict (lipCap D p s) ≤ volume.restrict (lipCap D p r) :=
    Measure.restrict_mono (inter_subset_inter_right _ (Metric.ball_subset_ball hsr)) le_rfl
  have hscale (s : ℝ) (hsr : s ≤ r) : ConstantPatch bc D n p s (oscillating A ε) f u := by
    obtain ⟨⟨U, hU, hsub, hdiff⟩, heq, hbc⟩ := hu
    refine ⟨⟨U, hU, (closure_mono (inter_subset_inter_right _ (Metric.ball_subset_ball hsr))).trans hsub,
      hdiff⟩, heq.mono (inter_subset_inter_right _ (Metric.ball_subset_ball hsr)), ?_⟩
    have hh : frontier D ∩ Metric.ball p s ⊆ frontier D ∩ Metric.ball p r :=
      inter_subset_inter_right _ (Metric.ball_subset_ball hsr)
    cases bc
    · exact hbc.mono hh
    · exact fun x hx => hbc x (hh hx)
  have hcenter (j : ℕ) : LipCenter bc D p (R j) :=
    hp.imp_right (fun h => ⟨h.1, (Metric.ball_subset_ball (hRle j)).trans h.2⟩)
  have hum := LipExcessStep.capMemLp ho hu.1
  have hcLp : MemLp (fun _ : Point d => c) 2 (volume.restrict (lipCap D p r)) := by
    let : IsFiniteMeasure (volume.restrict (lipCap D p r)) :=
      isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
    exact memLp_const _
  refine ⟨hum.sub hcLp, ?_⟩
  choose a B hfit hmin using fun j : ℕ =>
    LipLeastSquares.proof Ω D n hd hD bc H p (R j) u hpc (hRad _ (hRpos j) (hRle j))
      (hum.mono_measure (hmu _ (hRle j)))
  let X := fun j => lipExcess D p (R j) u (a j) (B j)
  let P := fun j => ‖B j‖
  let e := fun j => K * (Real.sqrt (ε / R j) + lipCurvature D p (R j))
  let g := fun j => K * R j * ‖f‖
  obtain ⟨N, hNt, hNr, hNε⟩ := stopScale hθ hθ₁ hε hεt htr
  change t ≤ R N at hNt
  change R N ≤ _ at hNr
  have hcurv (j : ℕ) : 0 ≤ lipCurvature D p (R j) ∧ lipCurvature D p (R j) ≤ θ ^ j := by
    classical
    unfold lipCurvature
    split_ifs with hh
    · exact ⟨le_rfl, by positivity⟩
    refine ⟨(hRpos j).le, ?_⟩
    rcases hr.2 with hr₁ | hU | hf
    · exact mul_le_of_le_one_right (by positivity) hr₁
    · exact False.elim (hh (.inl (by simp [hU])))
    · exact False.elim (hh (.inr hf))
  have hsumE : (∑ j ∈ Finset.range N, e j) ≤ E := by
    simp only [e, E, ← Finset.mul_sum, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (reverseErrors hθ hθ₁ hr.1 hε.le N (hεt.trans hNt))
      ((Finset.sum_le_sum fun j _ => (hcurv j).2).trans (geometricBound hθ.le hθ₁ N))) hK.le
  have hsumG : (∑ j ∈ Finset.range N, g j) ≤ G * (r * ‖f‖) := by
    have hh : (∑ j ∈ Finset.range N, g j) =
        K * (∑ j ∈ Finset.range N, θ ^ j) * (r * ‖f‖) := by
      simp only [Finset.mul_sum, Finset.sum_mul, g, R]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hh]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (geometricBound hθ.le hθ₁ N) hK.le) (mul_nonneg hr.1.le (norm_nonneg f))
  have hrec (j : ℕ) (hj : j < N) : X (j + 1) ≤ X j / 2 + e j * (X j + P j) + g j ∧
      P (j + 1) ≤ P j + K * X j := by
    have h := hstep A hA hAs hAb χ χstar H hCH D n hD bc p (R j) ε f u
      (hRad _ (hRpos j) (hRle j)) (hcenter j) hε (hNε j hj) (hscale _ (hRle j))
      (a j) (a (j+1)) (B j) (B (j+1)) (hfit j) (hfit _) (hmin j) (by rw [← hRj]; exact hmin (j + 1))
    simpa only [X, P, e, g, hRj] using h
  have hend := hiter N X P e g
    (fun j _ => ⟨mul_nonneg (Real.rpow_nonneg (hRpos j).le _) lpNorm_nonneg, norm_nonneg _⟩)
    (fun j _ => ⟨mul_nonneg hK.le (add_nonneg (Real.sqrt_nonneg _) (hcurv j).1), mul_nonneg (mul_nonneg hK.le (hRpos j).le) (norm_nonneg f)⟩)
    hsumE (fun j hj => (hrec j hj).1) (fun j hj => (hrec j hj).2) N le_rfl
  let U := r ^ (-1 - (d : ℝ) / 2) * normLp 2 (volume.restrict (lipCap D p r)) (fun x => u x - c)
  have hU : 0 ≤ U := mul_nonneg (Real.rpow_nonneg hr.1.le _) lpNorm_nonneg
  have hconst : LipAffine bc D n H p c 0 := by
    intro _
    cases bc with
    | dirichlet => exact ⟨hc rfl, 0, fun _ => by simp⟩
    | conormal =>
      have he : (vec fun _ : Fin m => 0) = (0 : Value m) := by ext i; rfl
      simp [conormal, flux, derivCoord, he]
  have hzero : R 0 = r := by simp [R]
  have hX : X 0 ≤ U := by simpa [X, U, hzero, lipExcess] using hmin 0 c 0 hconst
  have hβ : 0 ≤ β := by dsimp [β, α]; positivity
  have hrpow (s : ℝ) (hs : 0 < s) : s ^ β * s ^ (-1 - (d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hs, show β + (-1 - (d : ℝ) / 2) = 0 by dsimp [β, α]; ring, Real.rpow_zero]
  let μ := volume.restrict (lipCap D p r)
  obtain ⟨haLp, haest⟩ := haff D n hD p r hpc hr (a 0 - c) (B 0)
  have hA0 : P 0 ≤ 2 * A₀ * U := by
    let v := fun x => a 0 + B 0 (x - p)
    have hdif : (fun x => a 0 - c + B 0 (x - p)) = (fun x => u x - c) - (u - v) := by
      funext x
      change _ = u x - c - (u x - (a 0 + B 0 (x - p)))
      abel
    have htri : normLp 2 μ (fun x => a 0 - c + B 0 (x - p)) ≤
        normLp 2 μ (fun x => u x - c) + normLp 2 μ (u - v) := by
      rw [hdif]
      have hf : MemLp (fun x => u x - c) 2 μ := hum.sub hcLp
      simpa only [normLp, show exponent 2 = 2 by norm_num [exponent]] using
        lpNorm_sub_le hf (by norm_num) (g := u - v)
    have hi : r ^ (-1 - (d : ℝ) / 2) * normLp 2 μ (u - v) ≤ U := by
      have hh := hX
      change R 0 ^ (-1 - (d : ℝ) / 2) * normLp 2 _ (u - v) ≤ U at hh
      rwa [hzero] at hh
    have hpow : r ^ (-(d : ℝ) / 2) = r * r ^ (-1 - (d : ℝ) / 2) := by
      calc
        _ = r ^ (1 + (-1 - (d : ℝ) / 2)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hr.1, Real.rpow_one]
    rw [hpow] at haest
    have hh := mul_le_mul_of_nonneg_left htri
        (mul_nonneg hA₀.le (mul_nonneg hr.1.le (Real.rpow_nonneg hr.1.le (-1 - (d : ℝ) / 2))))
    apply le_of_mul_le_mul_left _ hr.1
    change r * ‖B 0‖ ≤ r * (2 * A₀ * U)
    have huv : r ^ (-1 - (d : ℝ) / 2) * normLp 2 μ (fun x => u x - c) = U := rfl
    linarith only [haest, hh, mul_le_mul_of_nonneg_left hi (mul_nonneg hr.1.le hA₀.le),
      congrArg (fun x => r * A₀ * x) huv, norm_nonneg (a 0 - c)]
  have htotal : X N + P N ≤ J * ((1 + 2 * A₀ + G) * (U + r * ‖f‖)) := by
    refine hend.trans (mul_le_mul_of_nonneg_left ?_ hJ.le)
    have h₁ := mul_nonneg (add_nonneg (by norm_num : 0 ≤ (1 : ℝ)) (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hA₀.le))
      (mul_nonneg hr.1.le (norm_nonneg f))
    nlinarith [mul_nonneg hG hU]
  have hct : bc = .dirichlet → a N = 0 := by
    intro hbc
    subst bc
    rcases hp with hp | ⟨hp, _⟩
    · exact (hfit N hp).1
    · cases hp
  refine ⟨a N, hct, ?_⟩
  let v := fun x => a N + B N (x - p)
  let μt := volume.restrict (lipCap D p t)
  obtain ⟨hv, _⟩ := haff D n hD p (R N) hpc (hRad _ (hRpos N) (hRle N)) (a N) (B N)
  obtain ⟨hB, _⟩ := haff D n hD p t hpc (hRad _ ht htr) 0 (B N)
  have hBLp : MemLp (fun x => B N (x - p)) 2 μt := by simpa [μt] using hB
  have hnormB := LipExcessStep.capPointwiseNorm ho hV.le (mul_nonneg ht.le (norm_nonneg (B N))) ht.le
    (hvol D n hD p hpc t ht ((hRad _ ht htr).2.imp_left (fun h => h.trans (by norm_num)))).2
    hBLp (fun x hx => by
      rw [mul_comm]
      exact (B N).le_opNorm_of_le (by simpa only [Metric.mem_ball, dist_eq_norm] using hx.2.le))
  have hXnorm : normLp 2 μt (u - v) ≤ (R N) ^ β * X N := by
    have hh := LipExcessStep.capNormRestrict hNt ((hum.mono_measure (hmu _ (hRle N))).sub hv)
    change normLp 2 μt (u-v) ≤ R N ^ β *
      (R N ^ (-1 - (d : ℝ) / 2) * normLp 2 _ (u-v))
    rw [← mul_assoc, hrpow _ (hRpos N), one_mul]
    exact hh
  have hsum : (fun x => u x - a N) = (u - v) + (fun x => B N (x - p)) := by
    funext x
    change _ = u x - (a N + B N (x - p)) + B N (x - p)
    abel
  have hsubμ : μt ≤ volume.restrict (lipCap D p (R N)) :=
    Measure.restrict_mono (inter_subset_inter_right _ (Metric.ball_subset_ball hNt)) le_rfl
  have hvsub : MemLp (u-v) 2 μt := ((hum.mono_measure (hmu _ (hRle N))).sub hv).mono_measure hsubμ
  have hvolPow : t ^ α * t = t ^ β := by
    calc
      _ = t ^ (α + 1) := by rw [Real.rpow_add ht, Real.rpow_one]
      _ = _ := by congr 1; dsimp [β]; ring
  have hNG : (R N) ^ β ≤ t ^ β * (2 / θ) ^ β := by
    rw [← Real.mul_rpow ht.le (by positivity), mul_comm t]
    exact Real.rpow_le_rpow (hRpos N).le hNr hβ
  rw [hsum]
  refine ⟨by simpa only [show exponent 2 = 2 by norm_num [exponent], μt] using hvsub.add hBLp, ?_⟩
  have hlpn : normLp 2 μt ((u - v) + fun x => B N (x - p)) ≤
      normLp 2 μt (u - v) + normLp 2 μt (fun x => B N (x - p)) := by
    simpa only [normLp, show exponent 2 = 2 by norm_num [exponent]] using lpNorm_add_le hvsub (by norm_num) (g := fun x => B N (x - p))
  refine hlpn.trans ((add_le_add hXnorm hnormB).trans ?_)
  change _ ≤ C * t ^ β * (U + r * ‖f‖)
  rw [show V ^ (1 / 2 : ℝ) * t ^ ((d : ℝ) / 2) * (t * ‖B N‖) =
    t ^ β * (V ^ (1 / 2 : ℝ) * P N) by
      dsimp [P]; have hh := hvolPow; dsimp [α] at hh; rw [← hh]; ring]
  have hXNN : 0 ≤ X N := mul_nonneg (Real.rpow_nonneg (hRpos N).le _) lpNorm_nonneg
  calc
    _ ≤ t ^ β * ((2 / θ) ^ β * X N + V ^ (1 / 2 : ℝ) * P N) := by
      rw [mul_add, ← mul_assoc (t ^ β) ((2 / θ) ^ β)]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hNG hXNN) _
    _ ≤ t ^ β * (L * (X N + P N)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [L]
      nlinarith [mul_nonneg (by positivity : 0 ≤ (2 / θ) ^ β) (norm_nonneg (B N)),
        mul_nonneg (by positivity : 0 ≤ V ^ (1 / 2 : ℝ)) hXNN]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htotal hL.le)
        (Real.rpow_nonneg ht.le β)
      convert hh using 1
      dsimp [C]
      ring

end BoundaryLayers
