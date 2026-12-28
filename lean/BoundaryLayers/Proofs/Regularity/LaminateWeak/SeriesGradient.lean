/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SpacesSharp.Series
import Mathlib.Analysis.Normed.Group.Tannery
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.NoKink

/-! Derivatives of cone series and comparison at a fixed center. -/

open Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers.LaminateWeak

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem derivative_sub_le {f : E → V} {a x : E} {ρ M H : ℝ}
    (hρ : 0 < ρ) (hM : ∀ y, ‖fderiv ℝ f y‖ ≤ M)
    (hH : ∀ y ∈ Metric.closedBall a ρ,
      DifferentiableAt ℝ (fderiv ℝ f) y ∧ ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ H) :
    ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ (max H (2 * M / ρ)) * ‖x - a‖ := by
  by_cases hx : x ∈ Metric.closedBall a ρ
  · exact ((convex_closedBall a ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hH y hy).1) (fun y hy => (hH y hy).2)
      (Metric.mem_closedBall_self hρ.le) hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hr : ρ ≤ ‖x - a‖ := by
      exact (lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx)).le
    calc
      _ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ f a‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hM x, hM a]
      _ = (2 * M / ρ) * ρ := (div_mul_cancel₀ _ hρ.ne').symm
      _ ≤ (2 * M / ρ) * ‖x - a‖ :=
        mul_le_mul_of_nonneg_left hr (div_nonneg (by linarith [hM a, norm_nonneg (fderiv ℝ f a)]) hρ.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem hasFDerivAt_series {ι : Type} {f : ι → E → V} {S : E → V} {M : ι → ℝ}
    {x : E} (hM : Summable M) (hM₀ : ∀ i, 0 ≤ M i)
    (hlip : ∀ i y z, ‖f i y - f i z‖ ≤ M i * ‖y - z‖)
    (hd : ∀ i, DifferentiableAt ℝ (f i) x)
    (hs : ∀ y, HasSum (fun i => f i y) (S y)) :
    HasFDerivAt S (∑' i, fderiv ℝ (f i) x) x := by
  have hS := SpacesSharp.differentiableAt_of_sum hM hM₀ hlip x hd hs
  convert hS.hasFDerivAt using 1
  ext v
  let q (g : E → V) (t : ℝ) := t⁻¹ • (g (x + t • v) - g x)
  have hlim (g : E → V) (hg : DifferentiableAt ℝ g x) :
      Tendsto (q g) (𝓝[≠] 0) (𝓝 (fderiv ℝ g x v)) := by
    have hv : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have H := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
    simpa [q, Function.comp_def] using H.tendsto_slope_zero
  have hq (t : ℝ) (i : ι) : ‖q (f i) t‖ ≤ M i * ‖v‖ := by
    by_cases ht : t = 0
    · simpa [q, ht] using mul_nonneg (hM₀ i) (norm_nonneg v)
    · dsimp only [q]
      rw [norm_smul, norm_inv]
      calc
        _ ≤ ‖t‖⁻¹ * (M i * ‖x + t • v - x‖) := by
          gcongr
          exact hlip i _ _
        _ = M i * ‖v‖ := by
          rw [add_sub_cancel_left, norm_smul]
          field_simp
  have H : Tendsto (fun t : ℝ => ∑' i, q (f i) t) (𝓝[≠] 0)
      (𝓝 (∑' i, fderiv ℝ (f i) x v)) :=
    tendsto_tsum_of_dominated_convergence (hM.mul_right ‖v‖)
    (fun i => hlim (f i) (hd i)) (Eventually.of_forall hq)
  have heq (t : ℝ) : (∑' i, q (f i) t) = q S t :=
    (((hs _).sub (hs x)).const_smul t⁻¹).tsum_eq
  have hAs : Summable (fun i => fderiv ℝ (f i) x) :=
    hM.of_norm_bounded fun i =>
      (hd i).hasFDerivAt.le_of_lip' (hM₀ i) (Eventually.of_forall fun y => hlip i y x)
  have heval := ((ContinuousLinearMap.apply ℝ V v).hasSum hAs.hasSum).tsum_eq
  exact heval.symm.trans (tendsto_nhds_unique (H.congr heq) (hlim S hS))

theorem cone_derivative_at_fixed_point (D : ℕ) (hD : 1 ≤ D) :
    ∃ K ≥ (0 : ℝ), ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {b : ℕ → ℝ} {B : ℝ × Point D → V}, ConeProfile b B →
      ∀ {a c : Point D}, a ≠ c → ∀ x,
        ‖fderiv ℝ (cone c B) x - fderiv ℝ (cone c B) a‖ ≤
          (K * (b 0 + b 1 + b 2) / ‖a - c‖) * ‖x - a‖ := by
  obtain ⟨K₁, hK₁, hb₁⟩ := RegConeDerivatives.proof D 1 hD
  obtain ⟨K₂, hK₂, hb₂⟩ := RegConeDerivatives.proof D 2 hD
  refine ⟨max (2 * K₂) (4 * K₁), by positivity, ?_⟩
  intro V _ _ _ b B hB a c hac x
  let r := ‖a - c‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hac)
  have hb := Cone.profile_nonneg_of_dim hD hB
  have hb01 : 0 ≤ b 0 + b 1 := add_nonneg (hb 0) (hb 1)
  have hb012 : 0 ≤ b 0 + b 1 + b 2 := add_nonneg hb01 (hb 2)
  obtain ⟨hsm, _, hlip⟩ := hb₁ V c b B hB
  have hM (y : Point D) : ‖fderiv ℝ (cone c B) y‖ ≤ K₁ * (b 0 + b 1 + b 2) := by
    by_cases hy : DifferentiableAt ℝ (cone c B) y
    · apply (hy.hasFDerivAt.le_of_lip' (mul_nonneg hK₁.le hb01)
        (Eventually.of_forall fun z => hlip z y)).trans
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hb 2)) hK₁.le
    · rw [fderiv_zero_of_not_differentiableAt hy]
      simp only [norm_zero]
      exact mul_nonneg hK₁.le hb012
  have hH (y : Point D) (hy : y ∈ Metric.closedBall a (r / 2)) :
      DifferentiableAt ℝ (fderiv ℝ (cone c B)) y ∧
        ‖fderiv ℝ (fderiv ℝ (cone c B)) y‖ ≤ 2 * K₂ * (b 0 + b 1 + b 2) / r := by
    have hsep : r / 2 ≤ ‖y - c‖ := by
      have h := norm_sub_le (a - y) (c - y)
      rw [sub_sub_sub_cancel_right, norm_sub_rev c y] at h
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
      linarith
    have hne : y ≠ c := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hsep))
    refine ⟨((hsm.contDiffAt (isOpen_compl_singleton.mem_nhds hne)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp), ?_⟩
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    have H := (hb₂ V c b B hB).2.1 y hne
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat,
      show (1 - (2 : ℤ)) = -1 by decide, zpow_neg_one] at H
    refine H.trans ?_
    have hi := inv_anti₀ (show 0 < r / 2 by positivity) hsep
    convert mul_le_mul_of_nonneg_left hi (mul_nonneg hK₂.le hb012) using 1
    field_simp
  refine (derivative_sub_le (by positivity : 0 < r / 2) hM hH).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply max_le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hb012) hr.le
  · rw [show 2 * (K₁ * (b 0 + b 1 + b 2)) / (r / 2) =
      (4 * K₁ * (b 0 + b 1 + b 2)) / r by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hb012) hr.le

theorem series_derivative_at_fixed_point {D : ℕ} (hD : 1 ≤ D)
    {ι : Type} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {L : ℝ} {c : ℕ → ℝ} {a : ι → Point D} {b : ι → ℕ → ℝ}
    {F₀ F : Point D → V} {B : ι → ℝ × Point D → V} (hF : ConeSeries L c a b F₀ B F)
    {p : Point D} (hp : ∀ i, p ≠ a i)
    (hweight : Summable fun i => (b i 0 + b i 1 + b i 2) / ‖p - a i‖) :
    DifferentiableAt ℝ F p ∧ ∃ C ≥ (0 : ℝ), ∀ x, (∀ i, x ≠ a i) →
      DifferentiableAt ℝ F x ∧ ‖fderiv ℝ F x - fderiv ℝ F p‖ ≤ C * ‖x - p‖ := by
  obtain ⟨K, hK, hcone⟩ := cone_derivative_at_fixed_point D hD
  obtain ⟨J, hJ, hLip⟩ := RegConeDerivatives.proof D 1 hD
  let M (i : ι) := J * (b i 0 + b i 1)
  have hb (i : ι) := Cone.profile_nonneg_of_dim hD (hF.profile i)
  have hM₀ (i : ι) : 0 ≤ M i := mul_nonneg hJ.le (add_nonneg (hb i 0) (hb i 1))
  have hM : Summable M := ((hF.summable 0).add (hF.summable 1)).mul_left _
  have hLip' (i : ι) := (hLip V (a i) (b i) (B i) (hF.profile i)).2.2
  let A (x : Point D) (i : ι) := fderiv ℝ (cone (a i) (B i)) x
  have hd (x : Point D) (hx : ∀ i, x ≠ a i) (i : ι) :
      DifferentiableAt ℝ (cone (a i) (B i)) x :=
    (((hLip V (a i) (b i) (B i) (hF.profile i)).1).differentiableOn (by simp)
      _ (hx i)).differentiableAt (isOpen_compl_singleton.mem_nhds (hx i))
  have hA (x : Point D) (hx : ∀ i, x ≠ a i) : Summable (A x) :=
    hM.of_norm_bounded fun i =>
      (hd x hx i).hasFDerivAt.le_of_lip' (hM₀ i) (Eventually.of_forall fun y => hLip' i y x)
  have hder (x : Point D) (hx : ∀ i, x ≠ a i) :
      HasFDerivAt F (fderiv ℝ F₀ x + ∑' i, A x i) x := by
    have hs := hasFDerivAt_series hM hM₀ hLip' (hd x hx) hF.hasSum
    convert (hF.smooth.differentiable (by simp) x).hasFDerivAt.add hs using 1
    funext y
    change F y = F₀ y + (F y - F₀ y)
    abel
  let W (i : ι) := K * ((b i 0 + b i 1 + b i 2) / ‖p - a i‖)
  have hW : Summable W := hweight.mul_left _
  have hW₀ (i : ι) : 0 ≤ W i :=
    mul_nonneg hK (div_nonneg (add_nonneg (add_nonneg (hb i 0) (hb i 1)) (hb i 2)) (norm_nonneg _))
  have hC₀ : 0 ≤ c 2 := (norm_nonneg _).trans (hF.bound 2 p)
  refine ⟨(hder p hp).differentiableAt, c 2 + ∑' i, W i,
    add_nonneg hC₀ (tsum_nonneg hW₀), fun x hx => ⟨(hder x hx).differentiableAt, ?_⟩⟩
  have hsm : ‖fderiv ℝ F₀ x - fderiv ℝ F₀ p‖ ≤ c 2 * ‖x - p‖ := by
    apply (convex_univ : Convex ℝ (univ : Set (Point D))).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hF.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y)
      (fun y _ => ?_) (mem_univ p) (mem_univ x)
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hF.bound 2 y
  have hdiff (i : ι) : ‖A x i - A p i‖ ≤ W i * ‖x - p‖ := by
    simpa only [A, W, mul_div_assoc] using hcone (hF.profile i) (hp i) x
  have hsum : ‖(∑' i, A x i) - ∑' i, A p i‖ ≤ (∑' i, W i) * ‖x - p‖ := by
    rw [← (hA x hx).tsum_sub (hA p hp), ← tsum_mul_right]
    have hbd : Summable (fun i => ‖A x i - A p i‖) :=
      (hW.mul_right ‖x - p‖).of_nonneg_of_le (fun _ => norm_nonneg _) hdiff
    exact (norm_tsum_le_tsum_norm hbd).trans (hbd.tsum_le_tsum hdiff (hW.mul_right _))
  rw [(hder x hx).fderiv, (hder p hp).fderiv, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hsm hsum)

omit [CompleteSpace V] in
theorem hasFDerivAt_zero_of_quadratic {f : E → V} {p : E} {C : ℝ}
    (h : ∀ᶠ x in 𝓝 p, ‖f x - f p‖ ≤ C * ‖x - p‖ ^ 2) :
    HasFDerivAt f (0 : E →L[ℝ] V) p := by
  apply hasFDerivAt_iff_isLittleO.mpr
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  have hsmall : ∀ᶠ x in 𝓝 p, ‖x - p‖ < ε / (|C| + 1) := by
    filter_upwards [Metric.ball_mem_nhds p (show 0 < ε / (|C| + 1) by positivity)] with x hx
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  filter_upwards [h, hsmall] with x hx hs
  simp only [zero_apply, sub_zero]
  calc
    _ ≤ C * ‖x - p‖ ^ 2 := hx
    _ ≤ (|C| + 1) * ‖x - p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (sq_nonneg _)
    _ ≤ ε * ‖x - p‖ := by
      rw [lt_div_iff₀ (by positivity : 0 < |C| + 1)] at hs
      nlinarith [mul_nonneg (norm_nonneg (x - p))
        (sub_nonneg.mpr (show (|C| + 1) * ‖x - p‖ ≤ ε by linarith))]

theorem profile_sub {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b c : ℕ → ℝ} {B P : ℝ × Point D → V} (hB : ConeProfile b B) (hP : ConeProfile c P) :
    ConeProfile (fun j => b j + c j) (B - P) := by
  refine ⟨hB.1.sub hP.1, ?_, fun z hz hr => by simp [hB.2.2 z hz hr, hP.2.2 z hz hr]⟩
  have ho : IsOpen (polarDomain (Point D)) := Cone.isOpen_polarDomain
  intro j z hz
  have hdB : ContDiffAt ℝ ∞ B z := (hB.1 z hz).contDiffAt (ho.mem_nhds hz)
  have hdP : ContDiffAt ℝ ∞ P z := (hP.1 z hz).contDiffAt (ho.mem_nhds hz)
  rw [iteratedFDeriv_sub_apply (hdB.of_le (by simp)) (hdP.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (hB.2.1 j z hz) (hP.2.1 j z hz))

theorem model_remainder_gradient {D : ℕ} (hD : 1 ≤ D)
    {ι : Type} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {L : ℝ} {c : ℕ → ℝ} {a : ι → Point D} {b : ι → ℕ → ℝ}
    {F₀ F : Point D → V} {B : ι → ℝ × Point D → V} (hF : ConeSeries L c a b F₀ B F)
    (i₀ : ι) {bP : ℕ → ℝ} {P : ℝ × Point D → V} (hP : ConeProfile bP P)
    (hweight : Summable fun i : {i // i ≠ i₀} =>
      (b i 0 + b i 1 + b i 2) / ‖a i₀ - a i‖)
    {C : ℝ}
    (hquad : ∀ᶠ x in 𝓝 (a i₀), ‖F x - cone (a i₀) P x - F (a i₀)‖ ≤ C * ‖x - a i₀‖ ^ 2) :
    ∃ K ≥ (0 : ℝ), ∀ x, (∀ i, x ≠ a i) →
      DifferentiableAt ℝ F x ∧
      ‖fderiv ℝ F x - fderiv ℝ (cone (a i₀) P) x‖ ≤ K * ‖x - a i₀‖ := by
  classical
  let p := a i₀
  let S (x : Point D) := F x - cone p (B i₀) x
  have hrest : ConeSeries L c (fun i : {i // i ≠ i₀} => a i) (fun i => b i) F₀
      (fun i => B i) S := by
    refine ⟨hF.smooth, hF.bound, hF.support, hF.centers.comp Subtype.val_injective,
      fun i => hF.profile i, fun j => (hF.summable j).comp_injective Subtype.val_injective,
      fun j => ?_, fun x => ?_⟩
    · refine le_trans ?_ (hF.sum_le j)
      exact Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun i _ => Cone.profile_nonneg_of_dim hD (hF.profile i) j) (fun _ => le_rfl)
        ((hF.summable j).comp_injective Subtype.val_injective) (hF.summable j)
    · have hh := (({i₀} : Finset ι).hasSum_compl_iff
        (f := fun i => cone (a i) (B i) x) (a := S x - F₀ x))
      have hs := hh.mpr (by convert hF.hasSum x using 1; simp only [Finset.sum_singleton, S]; abel)
      let e : {i : ι // i ≠ i₀} ≃ {i : ι // i ∉ ({i₀} : Finset ι)} :=
        Equiv.subtypeEquivRight fun i => by simp
      exact e.hasSum_iff.mpr hs
  have hp (i : {i // i ≠ i₀}) : p ≠ a i := fun h => i.2 (hF.centers h.symm)
  obtain ⟨hSp, Ks, hKs, hSx⟩ := series_derivative_at_fixed_point hD hrest hp hweight
  let U := cone p (B i₀ - P)
  have hU (x : Point D) : U x = cone p (B i₀) x - cone p P x := by simp [U, cone, smul_sub]
  let R (x : Point D) := F x - cone p P x
  have hR : R = S + U := by
    funext x
    change F x - cone p P x = S x + U x
    rw [hU]
    dsimp [S]
    abel
  have hRp : HasFDerivAt R 0 p := hasFDerivAt_zero_of_quadratic (by
    simpa [R, p, cone] using hquad)
  have hUp : DifferentiableAt ℝ U p := by
    have he : U = R - S := by rw [hR]; abel
    rw [he]
    exact hRp.differentiableAt.sub hSp
  have hpU := profile_sub (hF.profile i₀) hP
  obtain ⟨Ku, hKu, hKu'⟩ := SpacesNoKink.cone_gradient D hD
  let W := Ku * ((b i₀ 0 + bP 0) + (b i₀ 1 + bP 1) + (b i₀ 2 + bP 2) + (b i₀ 3 + bP 3))
  have hb := Cone.profile_nonneg_of_dim hD (hF.profile i₀)
  have hbp := Cone.profile_nonneg_of_dim hD hP
  have hW : 0 ≤ W := by
    dsimp only [W]
    exact mul_nonneg hKu.le
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hb 0) (hbp 0))
        (add_nonneg (hb 1) (hbp 1))) (add_nonneg (hb 2) (hbp 2))) (add_nonneg (hb 3) (hbp 3)))
  refine ⟨Ks + W, add_nonneg hKs hW, fun x hx => ?_⟩
  obtain ⟨hSdx, hSbd⟩ := hSx x fun i => hx i
  have hUdx := ((Cone.cone_smooth p hpU).contDiffAt
    (isOpen_compl_singleton.mem_nhds (hx i₀))).differentiableAt (by simp)
  have hPdx := ((Cone.cone_smooth p hP).contDiffAt
    (isOpen_compl_singleton.mem_nhds (hx i₀))).differentiableAt (by simp)
  have hRdx : DifferentiableAt ℝ R x := by
    rw [hR]
    exact hSdx.add hUdx
  have hFdx : DifferentiableAt ℝ F x := by
    convert hRdx.add hPdx using 1
    funext y
    exact (sub_add_cancel _ _).symm
  refine ⟨hFdx, ?_⟩
  have hRder (y : Point D) (hs : DifferentiableAt ℝ S y) (hu : DifferentiableAt ℝ U y) :
      fderiv ℝ R y = fderiv ℝ S y + fderiv ℝ U y := by
    rw [hR, fderiv_add hs hu]
  rw [← fderiv_sub hFdx hPdx]
  change ‖fderiv ℝ R x‖ ≤ _
  rw [← sub_zero (fderiv ℝ R x), ← hRp.fderiv, hRder x hSdx hUdx, hRder p hSp hUp,
    add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hSbd (hKu' V p _ _ hpU hUp x p))

end BoundaryLayers.LaminateWeak
