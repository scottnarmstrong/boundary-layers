/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Principal
public import BoundaryLayers.Statements.Main.Principal
public import BoundaryLayers.Statements.Regularity.Kernel
import all BoundaryLayers.Proofs.Regularity.Principal.Single
import all BoundaryLayers.Proofs.Regularity.Principal.Sum
import all BoundaryLayers.Proofs.Regularity.Principal.Local
import all BoundaryLayers.Proofs.Regularity.Principal.Headline
import all BoundaryLayers.Proofs.Regularity.Principal.Polar
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Weak
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Measure

/-! The principal-value decomposition. -/

open Set MeasureTheory Filter Metric Topology
open scoped ContDiff

namespace BoundaryLayers.Principal

open SpacesNoKink

variable {D : ℕ} {ι V : Type} [Countable ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [Countable ι] in
private theorem absolute_principal_pairings [Nontrivial (Point D)] (hD : 1 ≤ D)
    {a : ι → Point D} {S : ι → ℝ} (hS₀ : ∀ i, 0 ≤ S i) (hSs : Summable S)
    {Θ : ι → Point D → Point D [×(D + 1)]→L[ℝ] V}
    (hΘ : ∀ i, ContinuousOn (Θ i) (sphere 0 1))
    (hmean : ∀ i, ∫ σ : sphere (0 : Point D) 1, Θ i σ ∂(volume : Measure (Point D)).toSphere = 0)
    (hSb : ∀ i σ, ‖σ‖ = 1 → ‖Θ i σ‖ ≤ S i)
    {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (v : Fin (D + 1) → Point D) {p : ι → V}
    (hp : ∀ i, Tendsto (fun ε : ℝ => ∫ x in {x | ε < ‖x - a i‖},
      φ x • (criticalKernel (a i) (Θ i) x) v) (𝓝[>] 0) (𝓝 (p i))) :
    Summable fun i => ‖p i‖ := by
  let E : (Point D [×(D + 1)]→L[ℝ] V) →L[ℝ] V := ContinuousMultilinearMap.apply ℝ _ V v
  obtain ⟨M, hM, hLip⟩ := smooth_test_lipschitz hφ hφc
  let A := M * (∫ x, nearKernel (0 : Point D) (D - 1) 1 x) + ∫ x, ‖φ x‖
  refine ((hSs.mul_right (A * ‖E‖))).of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_)
  obtain ⟨q, hq, hqb, _, _⟩ :=
    critical_pairing_limit hD (a i) (hΘ i) (hmean i) (hS₀ i) (hSb i) hφ.continuous hφc hM hLip
  have hEq : p i = E q := by
    apply tendsto_nhds_unique (hp i)
    refine (E.continuous.tendsto q |>.comp hq).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi := cut_kernel_integrable (a := a i) (hΘ i) (hS₀ i) (hSb i) hε
      (hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hφc)
    change E (∫ x in {x | ε < ‖x - a i‖}, φ x • criticalKernel (a i) (Θ i) x) = _
    rw [← E.integral_comp_comm hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change E (φ x • criticalKernel (a i) (Θ i) x) = _
      rw [map_smul]
      rfl
  rw [hEq]
  calc
    _ ≤ ‖E‖ * ‖q‖ := E.le_opNorm q
    _ ≤ ‖E‖ * (S i * A) := mul_le_mul_of_nonneg_left hqb (norm_nonneg E)
    _ = _ := by ring

omit [CompleteSpace V] in
private theorem smooth_component {F₀ : Point D → V} (hs : ContDiff ℝ ∞ F₀)
    (hc : HasCompactSupport F₀) (j : ℕ) {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v : Fin j → Point D) :
    (-1 : ℝ) ^ j • (∫ x, iteratedFDeriv ℝ j φ x v • F₀ x) =
      ∫ x, φ x • revTensor j (iteratedFDeriv ℝ j F₀ x) v := by
  have he := pairing_of_steps F₀ j
    (fun m _ => (hs.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport (hc.iteratedFDeriv m))
    (fun m _ => smooth_steps hs m) φ hφ hφc v
  rw [he, smul_smul, ← mul_pow]
  norm_num
  rfl

private theorem regular_series_pairing (hD : 2 ≤ D) {L R : ℝ} (hR : 0 < R) (hLR : L ≤ R)
    {c : ℕ → ℝ} {a : ι → Point D} {b : ι → ℕ → ℝ} {F₀ F : Point D → V} {B : ι → ℝ × Point D → V}
    (h : ConeSeries L c a b F₀ B F) (hF₀c : HasCompactSupport F₀)
    {g : ι → Point D → Point D [×(D + 1)]→L[ℝ] V} {w : ι → Point D [×(D + 1)]→L[ℝ] V}
    {Θ : ι → Point D → Point D [×(D + 1)]→L[ℝ] V} {S : ι → ℝ}
    (hS₀ : ∀ i, 0 ≤ S i) (hSs : Summable S)
    (hpiece : ∀ i, CriticalPiece (S i) (a i) (cone (a i) (B i)) (g i) (w i) (Θ i))
    {K : ℝ} (hK : 0 ≤ K)
    (hgb : ∀ᵐ x ∂volume, ‖revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) F₀ x)‖ ≤
      K * ‖x - (0 : Point D)‖ ^ (-((D - 1 : ℕ) : ℝ))) :
    let G₀ x := revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) F₀ x)
    let g' := Sum.elim (fun _ : Unit => G₀) g
    ∀ (φ : Point D → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Fin (D + 1) → Point D,
      ∃ p : ι → V, (Summable fun i => ‖p i‖) ∧
        (∀ i, Tendsto (fun ε : ℝ => ∫ x in {x | ε < ‖x - a i‖}, φ x • (criticalKernel (a i) (Θ i) x) v)
          (𝓝[>] 0) (𝓝 (p i))) ∧
        (-1 : ℝ) ^ (D + 1) • (∫ x, iteratedFDeriv ℝ (D + 1) φ x v • F x) =
          (∫ x, φ x • (∑' i, g' i x) v) + (∑' i, φ (a i) • w i v) + ∑' i, p i := by
  classical
  let G₀ x := revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) F₀ x)
  let g' := Sum.elim (fun _ : Unit => G₀) g
  change ∀ φ, _ → _ → ∀ v, _
  intro φ hφ hφc v
  have hD' : 1 ≤ D := by omega
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  choose p hp he using fun i => (hpiece i).pairing φ hφ hφc v
  have hps := absolute_principal_pairings hD' hS₀ hSs (fun i => (hpiece i).smooth)
    (fun i => (hpiece i).mean) (fun i => (hpiece i).angular) hφ hφc v hp
  refine ⟨p, hps, hp, ?_⟩
  let E : (Point D [×(D + 1)]→L[ℝ] V) →L[ℝ] V := ContinuousMultilinearMap.apply ℝ _ V v
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hms : Summable (fun i => φ (a i) • w i v) := by
    apply Summable.of_norm
    refine (hSs.mul_right (|M| * ‖E‖)).of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_)
    rw [norm_smul]
    calc
      _ ≤ |M| * (‖E‖ * S i) := mul_le_mul ((hM _).trans (le_abs_self _))
        ((E.le_opNorm (w i)).trans (mul_le_mul_of_nonneg_left (hpiece i).mass (norm_nonneg _)))
        (norm_nonneg _) (abs_nonneg _)
      _ = _ := by ring
  let a' : Sum Unit ι → Point D := Sum.elim (fun _ => 0) a
  let S' : Sum Unit ι → ℝ := Sum.elim (fun _ => K) S
  have hS'₀ (i) : 0 ≤ S' i := by cases i with | inl u => exact hK | inr i => exact hS₀ i
  have hS' : Summable S' := ((hasSum_fintype (fun u : Unit => S' (.inl u))).sum hSs.hasSum).summable
  have hgm (i : Sum Unit ι) : AEStronglyMeasurable (g' i) volume := by
    cases i with
    | inl u => exact ((revTensor (D + 1)).continuous.comp (h.smooth.continuous_iteratedFDeriv (by
        simp))).aestronglyMeasurable
    | inr i => exact (hpiece i).measurable
  have hg'b (i : Sum Unit ι) : ∀ᵐ x ∂volume, ‖g' i x‖ ≤ S' i * ‖x - a' i‖ ^ (-((D - 1 : ℕ) : ℝ)) := by
    cases i with
    | inl u => exact hgb
    | inr i => exact (hpiece i).regular
  have hgi (i : Sum Unit ι) : LocallyIntegrable (g' i) volume :=
    locallyIntegrable_of_kernel hD' (a' i) (by omega) (hS'₀ i) (hgm i) (hg'b i)
  have hGi : LocallyIntegrable (fun x => ∑' i, g' i x) volume :=
    locallyIntegrable_kernel_series hD' (by omega) a' hS'₀ hS' hgm hg'b
  have hgs := E.hasSum (pairing_kernel_series hD' (by omega) a' hS'₀ hS' hgm hg'b hφ.continuous hφc)
  have hge (i : Sum Unit ι) : E (∫ x, φ x • g' i x) = ∫ x, φ x • (g' i x) v := by
    rw [← E.integral_comp_comm ((hgi i).integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change E (φ x • g' i x) = _
      rw [map_smul]
      rfl
  have hGe : E (∫ x, φ x • (∑' i, g' i x)) = ∫ x, φ x • (∑' i, g' i x) v := by
    rw [← E.integral_comp_comm (hGi.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change E (φ x • (∑' i, g' i x)) = _
      rw [map_smul]
      rfl
  rw [hGe] at hgs
  have hgp : HasSum (fun i => ∫ x, φ x • (g' i x) v) (∫ x, φ x • (∑' i, g' i x) v) :=
    hgs.congr_fun (fun i => (hge i).symm)
  let f : Sum Unit ι → Point D → V := Sum.elim (fun _ => F₀) (fun i => cone (a i) (B i))
  have hfi (i) : Integrable (f i) volume := by
    cases i with
    | inl u => exact h.smooth.continuous.integrable_of_hasCompactSupport hF₀c
    | inr i =>
      have hi := cone_integrable hD' (a i) (h.profile i) 0 (by omega)
      exact (continuousMultilinearCurryFin0 ℝ (Point D)
          V).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi
  have hF (x) : HasSum (f · x) (F x) := by
    have hleft : HasSum (fun u : Unit => f (.inl u) x) (F₀ x) := by simp [f]
    have hright : HasSum (fun i : ι => f (.inr i) x) (F x - F₀ x) := h.hasSum x
    have hall := HasSum.sum (f := fun i : Sum Unit ι => f i x) hleft hright
    rwa [add_comm (F₀ x), sub_add_cancel] at hall
  have hfP := (pairing_hasSum (fun i => (hfi i).aestronglyMeasurable) (Eventually.of_forall hF)
    (finite_function_series hD' hR hLR h hfi) (eval_continuous hφ v) (eval_compact hφc v)).const_smul
    ((-1 : ℝ) ^ (D + 1))
  let mass : Sum Unit ι → V := Sum.elim (fun _ => 0) (fun i => φ (a i) • w i v)
  let pv : Sum Unit ι → V := Sum.elim (fun _ => 0) p
  have hmP : HasSum mass (∑' i, φ (a i) • w i v) := by
    simpa only [zero_add] using (show HasSum (fun _ : Unit => (0 : V)) 0 from hasSum_zero).sum hms.hasSum (f := mass)
  have hpP : HasSum pv (∑' i, p i) := by
    simpa only [zero_add] using (show HasSum (fun _ : Unit =>
        (0 : V)) 0 from hasSum_zero).sum (Summable.of_norm hps).hasSum (f := pv)
  refine hfP.unique (((hgp.add hmP).add hpP).congr_fun (fun i => ?_))
  cases i with
  | inl u => simpa only [f, g', G₀, mass, pv, Sum.elim_inl, add_zero] using smooth_component h.smooth hF₀c _ hφ hφc v
  | inr i => exact he i

end BoundaryLayers.Principal

namespace BoundaryLayers

open Principal SpacesNoKink

public theorem RegSpacePrincipal.proof : RegSpacePrincipal.Stmt := by
  classical
  intro D L hD
  have hD' : 1 ≤ D := by omega
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  let k := D - 1
  have hk : 0 < k := by dsimp [k]; omega
  have hkD : k < D := by dsimp [k]; omega
  let R := max 1 L
  have hR : 0 < R := one_pos.trans_le (le_max_left _ _)
  have hLR : L ≤ R := le_max_right _ _
  obtain ⟨Q, hQ, hcone⟩ := critical_cone D hD
  let A := ∫ x, nearKernel (0 : Point D) k 1 x
  have hA : 0 ≤ A := integral_nonneg (nearKernel_nonneg _ _ _)
  let P := R ^ (k : ℝ) + Q
  have hP : 0 < P := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hR.le _) hQ
  let C := 2 * (1 + A) * P
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ι V _ _ _ _ c a b F₀ B F h
  have hc (m) : 0 ≤ c m := (norm_nonneg _).trans (h.bound m 0)
  let N := ∑ m ∈ Finset.range (D + 3), c m
  have hN : 0 ≤ N := Finset.sum_nonneg fun m _ => hc m
  have hcN : c (D + 1) ≤ N :=
    Finset.single_le_sum (fun m _ => hc m) (Finset.mem_range.mpr (by omega : D + 1 < D + 3))
  have hb (i m) : 0 ≤ b i m := Cone.profile_nonneg_of_dim hD' (h.profile i) m
  have hF₀c : HasCompactSupport F₀ := by
    apply (isCompact_closedBall (0 : Point D) R).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have ht : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hn
    exact hx (h.support x (hLR.trans ht.le))
  let S (i : ι) := Q * ∑ m ∈ Finset.range (D + 3), b i m
  have hS₀ (i) : 0 ≤ S i := mul_nonneg hQ.le (Finset.sum_nonneg fun m _ => hb i m)
  obtain ⟨hsb, hleb⟩ := sum_weights h.summable h.sum_le (D + 3)
  have hSs : Summable S := hsb.mul_left Q
  have hSle : ∑' i, S i ≤ Q * N := by
    rw [show (∑' i, S i) = Q * (∑' i, ∑ m ∈ Finset.range (D + 3), b i m) from tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hleb hQ.le
  choose g w Θ hpiece using fun i => hcone V (a i) (b i) (B i) (h.profile i)
  let G₀ x := revTensor (D + 1) (iteratedFDeriv ℝ (D + 1) F₀ x)
  let K := R ^ (k : ℝ) * c (D + 1)
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hR.le _) (hc _)
  have hgb : ∀ᵐ x ∂volume, ‖G₀ x‖ ≤ K * ‖x - (0 : Point D)‖ ^ (-(k : ℝ)) := by
    filter_upwards [Measure.ae_ne volume (0 : Point D)] with x hx
    change ‖revTensor (D + 1) _‖ ≤ _
    rw [(revTensor (D + 1)).norm_map]
    have hsmooth := smooth_kernel_bound hR (hc (D + 1)) (h.bound (D + 1))
      (fun x hx => deriv_zero_outside F₀ 0 R
        (fun y hy => h.support y (hLR.trans (by simpa only [sub_zero] using hy)))
        (D + 1) x (by simpa using hx)) k x hx
    refine hsmooth.trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact indicator_le_self' (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) x
  let g' : Sum Unit ι → Point D → Point D [×(D + 1)]→L[ℝ] V := Sum.elim (fun _ => G₀) g
  let a' : Sum Unit ι → Point D := Sum.elim (fun _ => 0) a
  let S' : Sum Unit ι → ℝ := Sum.elim (fun _ => K) S
  let G x := ∑' i, g' i x
  have hS'₀ (i) : 0 ≤ S' i := by cases i with | inl u => exact hK | inr i => exact hS₀ i
  have hS' := (HasSum.sum (f := S') (show HasSum (fun u : Unit => S' (.inl u)) K by simp [S'])
    hSs.hasSum)
  have hS'le : ∑' i, S' i ≤ P * N := by
    rw [hS'.tsum_eq, show P * N = R ^ (k : ℝ) * N + Q * N by dsimp [P]; ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hcN (Real.rpow_nonneg hR.le _)) hSle
  have hg' (i : Sum Unit ι) : AEStronglyMeasurable (g' i) volume := by
    cases i with
    | inl u => exact ((revTensor (D + 1)).continuous.comp (h.smooth.continuous_iteratedFDeriv (by
        simp))).aestronglyMeasurable
    | inr i => exact (hpiece i).measurable
  have hg'b (i : Sum Unit ι) : ∀ᵐ x ∂volume, ‖g' i x‖ ≤ S' i * ‖x - a' i‖ ^ (-(k : ℝ)) := by
    cases i with
    | inl u => exact hgb
    | inr i => exact (hpiece i).regular
  have hCN : Q * N ≤ C * N := by
    apply mul_le_mul_of_nonneg_right _ hN
    have hQP : Q ≤ P := le_add_of_nonneg_left (Real.rpow_nonneg hR.le _)
    exact hQP.trans (le_mul_of_one_le_left hP.le (by linarith))
  have hmass : Summable (fun i => ‖w i‖) :=
    hSs.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => (hpiece i).mass)
  refine ⟨G, w, Θ, ⟨locallyIntegrable_kernel_series hD' hkD a' hS'₀ hS'.summable hg' hg'b,
    ?_, hmass, (hmass.tsum_le_tsum (fun i => (hpiece i).mass) hSs).trans (hSle.trans hCN),
    (fun i => (hpiece i).smooth), ⟨S, hSs, hSle.trans hCN, fun i => (hpiece i).angular⟩,
    (fun i => (hpiece i).mean), ?_⟩⟩
  · have hkernel : ∀ᵐ x ∂volume, ‖G x‖ₑ ≤ ∑' i, ENNReal.ofReal (S' i * ‖x - a' i‖ ^ (-(k : ℝ))) := by
      filter_upwards [ae_all_iff.2 hg'b] with x hx
      change ‖∑' i, g' i x‖ₑ ≤ _
      refine (enorm_tsum_le_tsum_enorm (f := fun i => g' i x)).trans (ENNReal.tsum_le_tsum fun i => ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hx i)
    intro t ht
    refine (distribution_of_kernel_sum hk hkD a' S' hS'₀ hS'.summable G hkernel t ht).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hkreal : (k : ℝ) = (D : ℝ) - 1 := by
      simpa only [Nat.cast_one, k] using (Nat.cast_sub (R := ℝ) hD')
    rw [hkreal]
    change (2 * (1 + A) * (∑' i, S' i) / t) ^ ((D : ℝ) / ((D : ℝ) - 1)) ≤ _
    have hws : 0 ≤ ∑' i, S' i := tsum_nonneg hS'₀
    have hdreal : (1 : ℝ) ≤ D := by exact_mod_cast hD'
    apply Real.rpow_le_rpow (by positivity) _ (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hdreal))
    apply (div_le_div_iff_of_pos_right ht).2
    calc
      _ ≤ 2 * (1 + A) * (P * N) := mul_le_mul_of_nonneg_left hS'le (by positivity)
      _ = C * N := by dsimp [C]; ring
  · exact regular_series_pairing hD hR hLR h hF₀c hS₀ hSs hpiece hK hgb

public theorem Regularity.Principal.of_inputs (h1 : RegDirichletKernel.Stmt)
    (h2 : RegNeumannKernel.Stmt) (h3 : RegLocalForm.Stmt) : Regularity.Principal.Stmt :=
  headline_of_series h1 h2 h3 RegSpacePrincipal.proof

end BoundaryLayers
