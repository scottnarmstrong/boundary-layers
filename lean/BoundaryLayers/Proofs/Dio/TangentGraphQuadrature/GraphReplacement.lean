/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Dio.Graph
public import BoundaryLayers.Statements.Found.Surface
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.TietzeExtension

/-! Inward graph estimates and tangent-plane quadrature.
AKMP L1422–1435, L1489–1516, L1566–1589, L1611–1626 and L1664–1675. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology BigOperators

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

private theorem norm_iteratedFDeriv_rescale
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V → W) (p x : V) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z => f (p + a • z)) x‖ =
      a ^ j * ‖iteratedFDeriv ℝ j f (p + a • x)‖ := by
  let L : V ≃L[ℝ] V :=
    { toLinearMap := a • ContinuousLinearMap.id ℝ V |>.toLinearMap
      invFun := fun z => a⁻¹ • z
      left_inv := fun z => by change a⁻¹ • a • z = z; rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      right_inv := fun z => by change a • a⁻¹ • z = z; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      continuous_toFun := continuous_id.const_smul a
      continuous_invFun := continuous_id.const_smul a⁻¹ }
  let g := fun z => f (p + z)
  have he := L.iteratedFDerivWithin_comp_right g
    (s := univ) uniqueDiffOn_univ (x := x) (mem_univ _) j
  simp only [preimage_univ, iteratedFDerivWithin_univ] at he
  change ‖iteratedFDeriv ℝ j (g ∘ L) x‖ = _
  rw [he]
  have hmap : (iteratedFDeriv ℝ j g (L x)).compContinuousLinearMap
      (fun _ => L.toContinuousLinearMap) = a ^ j • iteratedFDeriv ℝ j g (L x) := by
    ext v
    change iteratedFDeriv ℝ j g (L x) (fun i => a • v i) =
      a ^ j • iteratedFDeriv ℝ j g (L x) v
    simpa using (iteratedFDeriv ℝ j g (L x)).toMultilinearMap.map_smul_univ (fun _ => a) v
  rw [hmap, norm_smul, Real.norm_of_nonneg (pow_nonneg ha.le _)]
  change a ^ j * ‖iteratedFDeriv ℝ j (fun z => f (p + z)) (a • x)‖ = _
  rw [iteratedFDeriv_comp_add_left]


private theorem graph_smooth (p n : Point d) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
    {h : Point (d - 1) → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (dioGraphPoint p n E h) :=
  (contDiff_const.add E.toContinuousLinearMap.contDiff).sub (hh.smul_const n)

private theorem tangent_inner_zero {n : Point d} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    (hE : LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0}) (z : Point (d - 1)) :
    inner ℝ (E z) n = 0 := by
  have hz : E z ∈ LinearMap.range E.toLinearMap := ⟨z, rfl⟩
  change E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) at hz
  rw [hE] at hz
  exact hz

private theorem tangent_normal_norm_sq {n : Point d}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} (hn : ‖n‖ = 1)
    (hE : LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0})
    (z : Point (d - 1)) (t : ℝ) :
    ‖E z - t • n‖ ^ 2 = ‖z‖ ^ 2 + t ^ 2 := by
  have hort : inner ℝ (E z) (-(t • n)) = 0 := by
    simp [inner_smul_right, tangent_inner_zero hE z]
  rw [sub_eq_add_neg]
  simpa [← pow_two, norm_smul, hn, sq_abs] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hort

private theorem graph_projected_norm {p n : Point d}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} (hn : ‖n‖ = 1)
    (hE : LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0})
    (h : Point (d - 1) → ℝ) (z : Point (d - 1)) :
    ‖z‖ ≤ ‖dioGraphPoint p n E h z - p‖ := by
  rw [dioGraphPoint, add_sub_assoc, add_sub_cancel_left]
  nlinarith [tangent_normal_norm_sq hn hE z (h z), sq_nonneg (h z),
    norm_nonneg z, norm_nonneg (E z - h z • n)]

private theorem pullback_support {p n : Point d} {R : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} (hn : ‖n‖ = 1)
    (hE : LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0})
    {h : Point (d - 1) → ℝ} {w : Point d → ℝ}
    (hw : tsupport w ⊆ Metric.ball p R) :
    (dioGraphPoint p n E h) ⁻¹' tsupport w ⊆ Metric.ball 0 R := by
  intro z hz
  have hball := hw hz
  rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
  simpa using (graph_projected_norm (p := p) hn hE h z).trans_lt hball

private theorem graph_jet_bound (p n : Point d)
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) {h : Point (d - 1) → ℝ}
    (hh : ContDiff ℝ ∞ h) (hn : ‖n‖ = 1) (z : Point (d - 1))
    {j : ℕ} (hj : 1 ≤ j) {M : ℝ} (hM : ‖iteratedFDeriv ℝ j h z‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (dioGraphPoint p n E h) z‖ ≤ 1 + M := by
  let L := E.toContinuousLinearMap
  let F := fun x => p + L x
  have hF : ContDiff ℝ ∞ F := contDiff_const.add L.contDiff
  have hfF : fderiv ℝ F = fun _ => L :=
    funext fun x => (L.hasFDerivAt.const_add p).fderiv
  have hFL : ‖iteratedFDeriv ℝ j F z‖ ≤ 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [← norm_iteratedFDeriv_fderiv, hfF]
    cases k with
    | zero => simpa [L] using E.norm_toContinuousLinearMap_le
    | succ k => simp [iteratedFDeriv_succ_const]
  have hc : ContDiff ℝ ∞ (fun x => h x • n) := hh.smul_const n
  have hcn : ‖iteratedFDeriv ℝ j (fun x => h x • n) z‖ ≤ M := by
    rw [iteratedFDeriv_smul_const_apply (hh.contDiffAt.of_le (by simp))]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    simpa [ContinuousLinearMap.norm_smulRight_apply, hn] using hM
  change ‖iteratedFDeriv ℝ j (fun x => F x - h x • n) z‖ ≤ _
  rw [fun_iteratedFDeriv_sub_apply (hF.contDiffAt.of_le (by simp))
    (hc.contDiffAt.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add hFL hcn)

private theorem scaledGraph_jet_bound
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : V → W} (hG : ContDiff ℝ ∞ G) (z : V) {a M : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    {j : ℕ} (hj : 1 ≤ j) (hM : ‖iteratedFDeriv ℝ j G z‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (fun y => a⁻¹ • (G (z + a • y) - G z)) 0‖ ≤ M := by
  have hg : ContDiff ℝ ∞ (fun y => G (z + a • y)) :=
    hG.comp (contDiff_const.add (contDiff_id.const_smul a))
  rw [iteratedFDeriv_const_smul_apply' ((hg.sub contDiff_const).contDiffAt.of_le (by simp)),
    fun_iteratedFDeriv_sub_apply (hg.contDiffAt.of_le (by simp)) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]
  simp only [Pi.zero_apply, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    norm_iteratedFDeriv_rescale _ _ _ ha, smul_zero, add_zero]
  calc
    a⁻¹ * (a ^ j * ‖iteratedFDeriv ℝ j G z‖) ≤ a⁻¹ * (a * ‖iteratedFDeriv ℝ j G z‖) := by
      gcongr
      simpa only [pow_one] using (pow_le_pow_of_le_one ha.le ha₁ hj)
    _ = ‖iteratedFDeriv ℝ j G z‖ := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    _ ≤ M := hM


private theorem norm_product_jet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V}
    {f g : V → ℝ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    {x : V} (hx : x ∈ s) (j : ℕ) {A B : ℝ}
    (hAjet : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hBjet : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ j (fun y => f y * g y) s x‖ ≤ 2 ^ j * A * B := by
  refine (norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hx (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen (j - i) hs hx]
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hAjet i hi') (Nat.cast_nonneg _))
        (hBjet (j - i) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hAjet i hi')))
    _ = 2 ^ j * A * B := by
      simp only [← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j

/-- AKMP L1566–1589 and L1611–1626. Rescale both sides of the chart before
bounding the jets of the slow weight. -/
public theorem DioPulledWeight.proof : @DioPulledWeight.Stmt d := by
  intro N R M _ hM
  let D : ℝ := 1 + M
  have hD : 1 ≤ D := by dsimp [D]; linarith
  let C : ℝ := (N.factorial : ℝ) * 2 ^ N * D ^ N
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity))
      (pow_pos (zero_lt_one.trans_le hD) _)
  refine ⟨C, hC, ?_⟩
  intro p n E h a B A ψ v ha ha₁ hA hB hn hE hh hhjet hψ hsupp hψjet
  let G := dioGraphPoint p n E h
  change SmoothNear (G '' univ ∩ tsupport ψ) v →
    ScaledDerivBound N a (G '' univ ∩ tsupport ψ) B v → _
  rintro ⟨U, hU, hTU, hv⟩ hvjet
  let η : Point (d - 1) → ℝ := fun z => ψ (G z) * v (G z)
  change ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball 0 (R * a) ∧ _
  have hG := graph_smooth p n E hh
  have hpull : tsupport η ⊆ G ⁻¹' tsupport ψ :=
    tsupport_mul_subset_left.trans (tsupport_comp_subset_preimage ψ hG.continuous)
  have hzero (z : Point (d - 1)) (hz : G z ∉ tsupport ψ) :
      η =ᶠ[𝓝 z] (fun _ => 0) := by
    have he : ∀ᶠ y in 𝓝 z, G y ∈ (tsupport ψ)ᶜ :=
      hG.continuous.continuousAt ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hz)
    filter_upwards [he] with y hy
    simp [η, image_eq_zero_of_notMem_tsupport (show G y ∉ tsupport ψ from hy)]
  have hmem (z : Point (d - 1)) (hz : G z ∈ tsupport ψ) :
      G z ∈ G '' univ ∩ tsupport ψ := ⟨mem_image_of_mem G (mem_univ z), hz⟩
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hpull.trans (pullback_support hn hE hsupp), ?_⟩
  · intro z
    by_cases hz : G z ∈ tsupport ψ
    · exact (hψ.comp hG).contDiffAt.mul
        (((hv (G z) (hTU (hmem z hz))).contDiffAt (hU.mem_nhds (hTU (hmem z hz)))).comp
          z hG.contDiffAt)
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero z hz)
  intro j hj z
  change a ^ j * ‖iteratedFDeriv ℝ j η z‖ ≤ C * A * B
  by_cases hz : G z ∈ tsupport ψ
  · let F := fun y : Point (d - 1) => a⁻¹ • (G (z + a • y) - G z)
    let S := fun w : Point d => G z + a • w
    let t := S ⁻¹' U
    let s := F ⁻¹' t
    let P := ψ ∘ S
    let V := v ∘ S
    have hF : ContDiff ℝ ∞ F :=
      ((hG.comp (contDiff_const.add (contDiff_id.const_smul a))).sub
        contDiff_const).const_smul a⁻¹
    have hS : ContDiff ℝ ∞ S := contDiff_const.add (contDiff_id.const_smul a)
    have ht : IsOpen t := hU.preimage hS.continuous
    have hs : IsOpen s := ht.preimage hF.continuous
    have hFS (y : Point (d - 1)) : S (F y) = G (z + a • y) := by
      simp [S, F, smul_smul, mul_inv_cancel₀ ha.ne', add_sub_cancel]
    have hF₀ : F 0 = 0 := by simp [F]
    have hS₀ : S 0 = G z := by simp [S]
    have h0t : (0 : Point d) ∈ t := by
      change S 0 ∈ U
      rw [hS₀]
      exact hTU (hmem z hz)
    have h0s : (0 : Point (d - 1)) ∈ s := by
      change F 0 ∈ t
      rwa [hF₀]
    have hP : ContDiffOn ℝ ∞ P t := (hψ.comp hS).contDiffOn
    have hV : ContDiffOn ℝ ∞ V t := hv.comp hS.contDiffOn (mapsTo_preimage _ _)
    have hPjet (i : ℕ) (hi : i ≤ N) : ‖iteratedFDeriv ℝ i P 0‖ ≤ A := by
      change ‖iteratedFDeriv ℝ i (fun w => ψ (G z + a • w)) 0‖ ≤ _
      simpa [norm_iteratedFDeriv_rescale _ _ _ ha] using hψjet i hi (G z) hz
    have hVjet (i : ℕ) (hi : i ≤ N) : ‖iteratedFDeriv ℝ i V 0‖ ≤ B := by
      change ‖iteratedFDeriv ℝ i (fun w => v (G z + a • w)) 0‖ ≤ _
      simpa [norm_iteratedFDeriv_rescale _ _ _ ha] using hvjet i hi (G z) (hmem z hz)
    have hWjet (i : ℕ) (hi : i ≤ j) :
        ‖iteratedFDerivWithin ℝ i (fun w => P w * V w) t (F 0)‖ ≤ 2 ^ N * A * B := by
      rw [hF₀]
      refine (norm_product_jet ht hP hV h0t i
        (fun k hk => hPjet k (hk.trans (hi.trans hj)))
        (fun k hk => hVjet k (hk.trans (hi.trans hj)))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hi.trans hj)) hA) hB
    have hFjet (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
        ‖iteratedFDerivWithin ℝ i F s 0‖ ≤ D ^ i := by
      rw [iteratedFDerivWithin_of_isOpen i hs h0s]
      have hzball := pullback_support hn hE hsupp (h := h) (show G z ∈ tsupport ψ from hz)
      refine (scaledGraph_jet_bound hG z ha ha₁ hi
        (graph_jet_bound p n E hh hn z hi (hhjet i hi (hij.trans hj) z hzball))).trans ?_
      simpa only [pow_one] using (pow_le_pow_right₀ hD hi)
    have hchain := norm_iteratedFDerivWithin_comp_le (hP.mul hV) hF.contDiffOn
      (n := j) (by simp) ht.uniqueDiffOn hs.uniqueDiffOn (mapsTo_preimage _ _) h0s hWjet hFjet
    rw [iteratedFDerivWithin_of_isOpen j hs h0s] at hchain
    have hfun : (fun w => P w * V w) ∘ F = fun y => η (z + a • y) := by
      funext y
      change ψ (S (F y)) * v (S (F y)) = _
      rw [hFS]
    rw [hfun, norm_iteratedFDeriv_rescale _ _ _ ha, smul_zero, add_zero] at hchain
    refine hchain.trans ?_
    calc
      _ ≤ (N.factorial : ℝ) * (2 ^ N * A * B) * D ^ N := by
        gcongr
      _ = C * A * B := by dsimp [C]; ring
  · have hopen : IsOpen (G ⁻¹' (tsupport ψ)ᶜ) :=
      (isClosed_tsupport ψ).isOpen_compl.preimage hG.continuous
    have hz' : z ∈ G ⁻¹' (tsupport ψ)ᶜ := hz
    have heq : EqOn η (fun _ => 0) (G ⁻¹' (tsupport ψ)ᶜ) := fun y hy => by
      simp [η, image_eq_zero_of_notMem_tsupport (show G y ∉ tsupport ψ from hy)]
    have hjet := iteratedFDerivWithin_congr (𝕜 := ℝ) heq hz' j
    rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := η) j hopen hz',
      iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
        (f := fun _ : Point (d - 1) => (0 : ℝ)) j hopen hz'] at hjet
    rw [hjet]
    cases j with
    | zero => simpa using mul_nonneg (mul_nonneg hC.le hA) hB
    | succ j => simpa [iteratedFDeriv_succ_const] using mul_nonneg (mul_nonneg hC.le hA) hB


private theorem graph_coordinates_surj
    {n : Point d} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    (hn : ‖n‖ = 1) (hE : LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0}) :
    Function.Surjective (fun q : Point (d - 1) × ℝ => E q.1 - q.2 • n) := by
  intro y
  let t := -inner ℝ y n
  have hy : y + t • n ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := by
    rw [hE]
    change inner ℝ (y + t • n) n = 0
    simp [inner_add_left, real_inner_smul_left, hn, t]
  obtain ⟨z, hz⟩ := hy
  refine ⟨(z, t), ?_⟩
  change E z = y + t • n at hz
  change E z - t • n = y
  rw [hz, add_sub_cancel_right]

private theorem graph_frontier {d : ℕ} {S : Set (Point d)} (hS : IsOpen S)
    {p n : Point d} {ρ : ℝ} (hρ : 0 < ρ)
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph S p n ρ E h) :
    (∀ r : ℝ, 0 < r → r ≤ ρ →
      frontier S ∩ Metric.ball p r ⊆ dioGraphPoint p n E h '' Metric.ball 0 r) ∧
    (dioGraphPoint p n E h '' Metric.ball 0 ρ ⊆ frontier S) := by
  obtain ⟨hn, hE, hh, _, _, hheight, hmem⟩ := hg
  let L : Point (d - 1) × ℝ →L[ℝ] Point d :=
    E.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _) -
      ((ContinuousLinearMap.id ℝ ℝ).smulRight n).comp (ContinuousLinearMap.snd ℝ _ _)
  let Φ := fun q => p + L q
  have hΦ (z : Point (d - 1)) (t : ℝ) : Φ (z, t) = p + E z - t • n := by
    change p + (E z - t • n) = _
    rw [add_sub_assoc]
  have hΦopen : IsOpenMap Φ :=
    (isOpenMap_add_left p).comp (L.isOpenMap (graph_coordinates_surj hn hE))
  rw [hS.frontier_eq]
  constructor
  · intro r _ hr x hx
    obtain ⟨⟨z, t⟩, hzt⟩ := graph_coordinates_surj hn hE (x - p)
    change E z - t • n = x - p at hzt
    have hxΦ : Φ (z, t) = x := by
      change p + (E z - t • n) = x
      rw [hzt, add_sub_cancel]
    have hxball : ‖E z - t • n‖ < r := by
      rw [hzt]
      exact Metric.mem_ball.mp hx.2
    have hz : z ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ?_ hxball
      nlinarith [tangent_normal_norm_sq hn hE z t, sq_nonneg t, norm_nonneg z,
        norm_nonneg (E z - t • n)]
    have hzρ := Metric.ball_subset_ball hr hz
    have htρ : t ∈ Ioo (-ρ) ρ := by
      have ht : |t| ≤ ‖E z - t • n‖ := by
        nlinarith [tangent_normal_norm_sq hn hE z t, sq_abs t, sq_nonneg ‖z‖,
          abs_nonneg t, norm_nonneg (E z - t • n)]
      exact abs_lt.mp ((ht.trans_lt hxball).trans_le hr)
    have hnotIn : ¬ h z < t := fun hlt =>
      hx.1.2 (hxΦ ▸ (by rw [hΦ]; exact (hmem z hzρ t htρ).2 hlt : Φ (z, t) ∈ S))
    have hnotBelow : ¬ t < h z := by
      intro hlt
      let V : Set (Point (d - 1) × ℝ) :=
        (Metric.ball 0 ρ ×ˢ Ioo (-ρ) ρ) ∩ {q | q.2 < h q.1}
      have hV : IsOpen V := (Metric.isOpen_ball.prod isOpen_Ioo).inter
        (isOpen_lt continuous_snd (hh.continuous.comp continuous_fst))
      have hxV : x ∈ Φ '' V := ⟨(z, t), ⟨⟨hzρ, htρ⟩, hlt⟩, hxΦ⟩
      obtain ⟨y, ⟨⟨⟨u, s⟩, ⟨⟨hu, hs⟩, hlt'⟩, rfl⟩, hy⟩⟩ :=
        mem_closure_iff.mp hx.1.1 _ (hΦopen _ hV) hxV
      rw [hΦ] at hy
      exact (not_lt_of_ge (le_of_lt hlt')) ((hmem u hu s hs).1 hy)
    have heq : t = h z := le_antisymm (le_of_not_gt hnotIn) (le_of_not_gt hnotBelow)
    exact ⟨z, hz, by simpa [hΦ, dioGraphPoint, heq] using hxΦ⟩
  · rintro x ⟨z, hz, rfl⟩
    have ht : h z ∈ Ioo (-ρ) ρ := by
      have hb := abs_lt.mp (hheight z hz)
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    refine ⟨?_, fun hIn => (lt_irrefl _) ((hmem z hz (h z) ht).1 hIn)⟩
    let f : ℝ → Point d := fun t => p + E z - t • n
    have hf : Continuous f := continuous_const.sub (continuous_id.smul continuous_const)
    have him : f '' Ioo (h z) ρ ⊆ S := by
      rintro _ ⟨t, ht', rfl⟩
      exact (hmem z hz t ⟨ht.1.trans ht'.1, ht'.2⟩).2 ht'.1
    have hcl : h z ∈ closure (Ioo (h z) ρ) := by
      rw [closure_Ioo ht.2.ne]
      exact ⟨le_rfl, ht.2.le⟩
    exact closure_mono him (image_closure_subset_closure_image hf ⟨h z, hcl, rfl⟩)

private theorem graph_height_bounds {h : Point (d - 1) → ℝ} (hh : ContDiff ℝ ∞ h)
    (h0 : h 0 = 0) (hd0 : fderiv ℝ h 0 = 0) {ρ M : ℝ} (hρ : 0 < ρ)
    (hessian : ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ M)
    {z : Point (d - 1)} (hz : z ∈ Metric.ball 0 ρ) :
    ‖fderiv ℝ h z‖ ≤ M * ‖z‖ ∧ |h z| ≤ M * ‖z‖ ^ 2 / 2 := by
  have hgrad : ∀ u ∈ Metric.ball (0 : Point (d - 1)) ρ,
      ‖fderiv ℝ h u‖ ≤ M * ‖u‖ := by
    intro u hu
    have hd : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
    have hle (y : Point (d - 1)) (hy : y ∈ Metric.ball 0 ρ) :
        ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ M := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hessian y hy
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd.differentiable (by simp) y) hle
      (convex_ball (0 : Point (d - 1)) ρ) (Metric.mem_ball_self hρ) hu
    simpa [hd0] using hb
  refine ⟨hgrad z hz, ?_⟩
  let g : ℝ → ℝ := fun t => fderiv ℝ h (t • z) z
  let Q : ℝ := M * ‖z‖ ^ 2
  have hg : Continuous g :=
    ((hh.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const
  have hQ : Continuous (fun t : ℝ => Q * t) := continuous_const.mul continuous_id
  have hstep (t : ℝ) : HasDerivAt (fun s : ℝ => h (s • z)) (g t) t := by
    have hl : HasDerivAt (fun s : ℝ => s • z) z t := by
      simpa only [id, one_smul] using (hasDerivAt_id t).smul_const z
    exact HasFDerivAt.comp_hasDerivAt t (hh.differentiable (by simp) (t • z)).hasFDerivAt hl
  have hint : (∫ t in (0 : ℝ)..1, g t) = h z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hstep t)
      (hg.intervalIntegrable _ _)]
    simp [h0]
  have hQint : (∫ t in (0 : ℝ)..1, Q * t) = Q / 2 := by
    have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ => (Q / 2) * s ^ 2) (Q * t) t := by
      convert HasDerivAt.const_mul (Q / 2) (hasDerivAt_pow 2 t) using 1
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hQ.intervalIntegrable _ _)]
    simp
  rw [← hint, ← hQint, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  apply intervalIntegral.integral_mono_on (by norm_num)
    (hg.norm.intervalIntegrable _ _) (hQ.intervalIntegrable _ _)
  intro t ht
  have htnorm : ‖t • z‖ = t * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
  have htz : t • z ∈ Metric.ball 0 ρ := by
    have hb : ‖z‖ < ρ := by simpa using hz
    rw [Metric.mem_ball, dist_zero_right, htnorm]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hb
  calc
    ‖g t‖ ≤ ‖fderiv ℝ h (t • z)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M * (t * ‖z‖)) * ‖z‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
      simpa [htnorm] using hgrad (t • z) htz
    _ = Q * t := by dsimp [Q]; ring

/-- AKMP L1422–1435 and L1489–1516. The inward chart covers the localized
boundary, with quadratic height and area errors. -/
public theorem DioGraphGeometry.proof : @DioGraphGeometry.Stmt d := by
  intro Ω p ρ M E h _ hρ hM hg hessian
  have hΩ : IsOpen Ω.interior := by
    obtain ⟨f, hf, hΩ, _⟩ := Ω.definingFunction
    rw [hΩ]
    exact isOpen_lt hf.continuous continuous_const
  obtain ⟨hcover, hfrontier⟩ := graph_frontier hΩ hρ hg
  refine ⟨hcover, hfrontier, ?_⟩
  intro z hz ε hε
  obtain ⟨hn, _, hh, h0, hd0, _, _⟩ := hg
  obtain ⟨hgrad, hheight⟩ := graph_height_bounds hh h0 hd0 hρ hessian hz
  have hJ : 1 ≤ dioGraphJacobian h z := by
    apply Real.one_le_sqrt.mpr
    linarith [sq_nonneg ‖fderiv ℝ h z‖]
  refine ⟨?_, hJ, ?_⟩
  · rw [← smul_sub]
    have hdiff : dioGraphPoint p (Ω.normal p) E h z - (p + E z) = -(h z • Ω.normal p) := by
      simp [dioGraphPoint]
    rw [hdiff, norm_smul, norm_neg, norm_smul, hn, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr hε.le), Real.norm_eq_abs]
    calc
      ε⁻¹ * |h z| ≤ ε⁻¹ * (M * ‖z‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hheight (inv_nonneg.mpr hε.le)
      _ = M * ‖z‖ ^ 2 / (2 * ε) := by ring
  · let u := ‖fderiv ℝ h z‖ ^ 2
    have hu : 0 ≤ u := sq_nonneg _
    have hsqrt : Real.sqrt (1 + u) ≤ 1 + u / 2 := by
      refine (Real.sqrt_le_left (by linarith)).2 ?_
      nlinarith [sq_nonneg u]
    have hu' : u ≤ (M * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgrad _
    change Real.sqrt (1 + u) - 1 ≤ _
    calc
      _ ≤ u / 2 := by linarith
      _ ≤ M ^ 2 * ‖z‖ ^ 2 / 2 := by rw [← mul_pow]; linarith


private theorem compact_support_of_ball {k : ℕ} {f : Point k → ℝ} {r : ℝ}
    (hf : tsupport f ⊆ Metric.ball 0 r) : HasCompactSupport f :=
  (isCompact_closedBall 0 r).of_isClosed_subset (isClosed_tsupport _) (hf.trans Metric.ball_subset_closedBall)

/-- AKMP L1489–1516 and L1664–1675. Use the area formula with the slow
weight evaluated at the graph point throughout the comparison. -/
public theorem DioGraphIntegralError.of_inputs (hArea : GraphSurfaceArea.Stmt) :
    @DioGraphIntegralError.Stmt d := by
  intro hd Ω p ρ r M B e E h w A K hp hr hrρ hM hB he hg hhess hw hws hA hK
  let G := dioGraphPoint p (Ω.normal p) E h
  let J := dioGraphJacobian h
  let U := Metric.ball (0 : Point (d - 1)) ρ
  let S := G '' U
  change (∀ z ∈ Metric.ball 0 r, |A (G z)| ≤ B ∧ |A (G z) - K z| ≤ e) →
    Integrable (fun x => w x * A x) (surface Ω) ∧
    Integrable (fun z => w (G z) * K z) ∧
    |(∫ x, w x * A x ∂surface Ω) - ∫ z, w (G z) * K z| ≤
      (e + B * M ^ 2 * r ^ 2 / 2) * ∫ z, |w (G z)|
  intro hclose
  obtain ⟨hcover, hfront, hgeom⟩ :=
    DioGraphGeometry.proof Ω p ρ M E h hp (hr.trans_le hrρ) hM hg hhess
  obtain ⟨hn, hE, hh, _, _, _, _⟩ := And.intro hg.1 hg.2
  have hG : Continuous G := (graph_smooth p (Ω.normal p) E hh).continuous
  have hJ : Continuous J := Real.continuous_sqrt.comp
    (continuous_const.add ((hh.continuous_fderiv (by simp)).norm.pow 2))
  have hpre : G ⁻¹' tsupport w ⊆ Metric.ball 0 r := pullback_support hn hE hws
  have hwsG : tsupport (w ∘ G) ⊆ Metric.ball 0 r :=
    (tsupport_comp_subset_preimage w hG).trans hpre
  have hwzero (z : Point (d - 1)) (hz : z ∉ Metric.ball 0 r) : w (G z) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz' => hz (hpre hz'))
  let f : C(boundary Ω, ℝ) := ⟨fun x => A x, continuousOn_iff_continuous_domRestrict.mp hA⟩
  obtain ⟨A', hA'⟩ := f.exists_restrict_eq (show IsClosed (boundary Ω) from isClosed_frontier)
  have hAeq (x : Point d) (hx : x ∈ boundary Ω) : A' x = A x :=
    DFunLike.congr_fun hA' ⟨x, hx⟩
  let F : Point d → ℝ := fun x => w x * A' x
  let fG : Point (d - 1) → ℝ := fun z => J z * F (G z)
  let fP : Point (d - 1) → ℝ := fun z => w (G z) * K z
  have hF : Continuous F := hw.mul A'.continuous
  have hfG : Integrable fG := (hJ.mul (hF.comp hG)).integrable_of_hasCompactSupport
    (compact_support_of_ball (tsupport_mul_subset_right.trans
      (tsupport_mul_subset_left.trans hwsG)))
  have hfP : Integrable fP := ((hw.comp hG).mul hK).integrable_of_hasCompactSupport
    (compact_support_of_ball (tsupport_mul_subset_left.trans hwsG))
  have hwG : Integrable (fun z => |w (G z)|) := by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using
      ((hw.comp hG).integrable_of_hasCompactSupport (compact_support_of_ball hwsG)).norm
  let density := fun z : Point (d - 1) => ENNReal.ofReal (J z)
  let μ := (volume.restrict U).withDensity density
  have hdens : Measurable density := hJ.measurable.ennreal_ofReal
  have hfin : ∀ᵐ z ∂volume.restrict U, density z < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hreal (z : Point (d - 1)) : (density z).toReal = J z :=
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  have hmap : Measure.map G μ = (surface Ω).restrict S :=
    hArea Ω.interior p (Ω.normal p) ρ E h hd (hr.trans_le hrρ) hg
  have hF_loc : IntegrableOn F S (surface Ω) := by
    rw [IntegrableOn, ← hmap]
    apply (integrable_map_measure hF.aestronglyMeasurable hG.measurable.aemeasurable).mpr
    rw [show μ = (volume.restrict U).withDensity density from rfl,
      integrable_withDensity_iff_integrable_smul' hdens hfin]
    simp only [hreal, smul_eq_mul, Function.comp_apply]
    exact hfG.integrableOn (s := U)
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hFout : ∀ᵐ x ∂surface Ω, x ∉ S → F x = 0 := by
    filter_upwards [hae] with x hx hxS
    have hxball : x ∉ Metric.ball p r := fun hxr =>
      hxS ((image_mono (Metric.ball_subset_ball hrρ)) (hcover r hr hrρ ⟨hx, hxr⟩))
    simp [F, image_eq_zero_of_notMem_tsupport (fun hs => hxball (hws hs))]
  have hFeq : F =ᵐ[surface Ω] fun x => w x * A x := by
    filter_upwards [hae] with x hx
    simp [F, hAeq x hx]
  have hquad : (∫ x, w x * A x ∂surface Ω) = ∫ z, fG z := calc
    _ = ∫ x, F x ∂surface Ω := (integral_congr_ae hFeq).symm
    _ = ∫ x in S, F x ∂surface Ω := (setIntegral_eq_integral_of_ae_compl_eq_zero hFout).symm
    _ = ∫ z, F (G z) ∂μ := by rw [← hmap, integral_map hG.measurable.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ z in U, fG z := by
      rw [show μ = (volume.restrict U).withDensity density from rfl,
        integral_withDensity_eq_integral_toReal_smul hdens hfin]
      simp only [hreal, smul_eq_mul, fG]
    _ = ∫ z, fG z := setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      have hz' : z ∉ Metric.ball 0 r := fun hb => hz (Metric.ball_subset_ball hrρ hb)
      simp [fG, F, hwzero z hz']
  refine ⟨(hF_loc.integrable_of_ae_notMem_eq_zero hFout).congr hFeq, hfP, ?_⟩
  let c : ℝ := e + B * M ^ 2 * r ^ 2 / 2
  have herr (z : Point (d - 1)) : |fG z - fP z| ≤ c * |w (G z)| := by
    by_cases hz : z ∈ Metric.ball 0 r
    · have hzU : z ∈ U := Metric.ball_subset_ball hrρ hz
      have hAz : A' (G z) = A (G z) := hAeq _ (hfront (mem_image_of_mem G hzU))
      have hJz := (hgeom z hzU 1 one_pos).2
      have hJn : 0 ≤ J z - 1 := sub_nonneg.mpr hJz.1
      have hJsmall : J z - 1 ≤ M ^ 2 * r ^ 2 / 2 := by
        have hz' : ‖z‖ < r := by simpa using hz
        exact hJz.2.trans (by gcongr)
      have hAmp : |A (G z) * J z - K z| ≤ c := calc
        _ = |(A (G z) - K z) + A (G z) * (J z - 1)| := by congr 1; ring
        _ ≤ |A (G z) - K z| + |A (G z)| * (J z - 1) := by
          simpa only [abs_mul, abs_of_nonneg hJn] using
            abs_add_le (A (G z) - K z) (A (G z) * (J z - 1))
        _ ≤ c := by
          have := mul_le_mul (hclose z hz).1 hJsmall hJn hB
          dsimp [c]
          linarith [(hclose z hz).2]
      have hfactor : fG z - fP z = w (G z) * (A (G z) * J z - K z) := by
        dsimp only [fG, fP, F]
        rw [hAz]
        ring
      rw [hfactor, abs_mul, mul_comm c]
      exact mul_le_mul_of_nonneg_left hAmp (abs_nonneg _)
    · simp [fG, fP, F, hwzero z hz]
  rw [hquad, show (∫ z, w (G z) * K z) = ∫ z, fP z from rfl, ← integral_sub hfG hfP]
  calc
    _ ≤ ∫ z, |fG z - fP z| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => fG z - fP z)
    _ ≤ ∫ z, c * |w (G z)| := by
      apply integral_mono _ (hwG.const_mul c) herr
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hfG.sub hfP).norm
    _ = _ := integral_const_mul _ _

end BoundaryLayers
