/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum

/-! The scaled displacement estimate for the Neumann conormal in SZ16
L2177–2193. The segment calculus is that of
BoundaryLayers/Proofs/Bdry/DirichletComparisonOnTheBoundary/TraceJets.lean. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.NeumannComparison

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

public theorem compJetBound {P : E → F} {u : F → G} {S : Set F}
    (hS : IsOpen S) (hu : ContDiffOn ℝ ∞ u S) (hP : ContDiff ℝ ∞ P)
    {x : E} (hx : P x ∈ S) (j : ℕ) (B D : ℝ)
    (hB : ∀ i ≤ j, ‖iteratedFDeriv ℝ i u (P x)‖ ≤ B)
    (hD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i P x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ j (u ∘ P) x‖ ≤ (j.factorial : ℝ) * B * D ^ j := by
  let T := P ⁻¹' S
  have hT : IsOpen T := hS.preimage hP.continuous
  have hxT : x ∈ T := hx
  have hf := norm_iteratedFDerivWithin_comp_le hu hP.contDiffOn (by simp : (j : ℕ∞ω) ≤ ∞)
    hS.uniqueDiffOn hT.uniqueDiffOn (mapsTo_preimage P S) hxT (C := B) (D := D)
  simp only [iteratedFDerivWithin_of_isOpen _ hS hx, iteratedFDerivWithin_of_isOpen _ hT hxT] at hf
  exact hf hB hD

private theorem sliceJet {H : E × ℝ → G} {S : Set (E × ℝ)} (hS : IsOpen S)
    (hH : ContDiffOn ℝ ∞ H S) {x : E} {t : ℝ} (hx : (x, t) ∈ S) (j : ℕ) :
    iteratedFDeriv ℝ j (fun w => H (w, t)) x =
      (iteratedFDeriv ℝ j H (x, t)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E ℝ) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  let Ht : E × ℝ → G := fun w => H ((0, t) + w)
  let T : Set (E × ℝ) := (fun w : E × ℝ => (0, t) + w) ⁻¹' S
  have hT : IsOpen T := hS.preimage (continuous_const.add continuous_id)
  have hLt : L x ∈ T := by simpa [T, L] using hx
  have ht : ContDiffOn ℝ ∞ Ht T :=
    hH.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have hpre : IsOpen (L ⁻¹' T) := hT.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (n := ∞) (i := j) ht hT.uniqueDiffOn hpre.uniqueDiffOn hLt (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ hpre hLt, iteratedFDerivWithin_of_isOpen _ hT hLt,
    show Ht = (fun w => H ((0, t) + w)) from rfl, iteratedFDeriv_comp_add_left] at he
  simpa [L, Ht, Function.comp_def] using he

/-- Vary the height parameter after taking the derivatives of the two slices. -/
public theorem sliceJetSubBound {H : E × ℝ → G} {S : Set (E × ℝ)}
    (hS : IsOpen S) (hH : ContDiffOn ℝ ∞ H S)
    (x : E) {b : ℝ} (hb : 0 ≤ b) (j : ℕ) (B : ℝ)
    (hx : ∀ t ∈ Icc 0 b, (x, t) ∈ S)
    (hB : ∀ t ∈ Icc 0 b, ‖iteratedFDeriv ℝ (j + 1) H (x, t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun w => H (w, b)) x -
      iteratedFDeriv ℝ j (fun w => H (w, 0)) x‖ ≤ B * b := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  let R := ContinuousLinearMap.inr ℝ E ℝ
  let J := iteratedFDeriv ℝ j H
  have hI : ∀ t ∈ Icc 0 b, HasFDerivAt (fun s => J (x, s))
      ((fderiv ℝ J (x, t)).comp R) t := by
    intro t ht
    have hd := ((hH (x,t) (hx t ht)).contDiffAt (hS.mem_nhds (hx t ht))).differentiableAt_iteratedFDeriv (m := j) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
    have hs : HasFDerivAt (fun s : ℝ => (x, s)) R t := by
      convert R.hasFDerivAt.const_add (x, (0 : ℝ)) using 1
      ext s <;> simp [R]
    exact hd.hasFDerivAt.comp t hs
  have hR : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    simp [R, Prod.norm_def]
  have hder t (ht : t ∈ Icc 0 b) : ‖(fderiv ℝ J (x, t)).comp R‖ ≤ B := by
    calc
      _ ≤ ‖fderiv ℝ J (x, t)‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ J (x, t)‖ := mul_le_of_le_one_right (norm_nonneg (fderiv ℝ J (x, t))) hR
      _ ≤ B := by
        rw [show ‖fderiv ℝ J (x, t)‖ = ‖iteratedFDeriv ℝ (j + 1) H (x, t)‖
          from norm_fderiv_iteratedFDeriv]
        exact hB t ht
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
  have hb' : b ∈ Icc 0 b := ⟨hb, le_rfl⟩
  have hm := (convex_Icc (0 : ℝ) b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t ht => (hI t ht).hasFDerivWithinAt) hder h0 hb'
  rw [sub_zero, Real.norm_of_nonneg hb] at hm
  rw [sliceJet hS hH (hx b hb') j, sliceJet hS hH (hx 0 h0) j]
  change ‖(J (x, b)).compContinuousLinearMap (fun _ => L) -
    (J (x, 0)).compContinuousLinearMap (fun _ => L)‖ ≤ _
  have hdiff : (J (x, b)).compContinuousLinearMap (fun _ => L) -
      (J (x, 0)).compContinuousLinearMap (fun _ => L) =
      (J (x, b) - J (x, 0)).compContinuousLinearMap (fun _ => L) := by
    ext v
    rfl
  rw [hdiff]
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp [L, Prod.norm_def]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hL)).trans hm)

private theorem clmJet {L : E →L[ℝ] F} {x : E} {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ ‖L‖ := by
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => simp [norm_iteratedFDeriv_one]
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun y => L y) = fun _ => L by
        funext y; exact L.fderiv]
      simp [iteratedFDeriv_succ_const]

private theorem linearPullbackJet {f : F → G} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F)
    (hL : ‖L‖ ≤ 1) (x : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hL))

/-- Smoothness and jets of the difference between a curved slice and its planar
projection, in microscopic coordinates. -/
public theorem displacedTrace {u : F → G} {S : Set F} (hS : IsOpen S)
    (hu : ContDiffOn ℝ ∞ u S) (v : E → F) (hv : ContDiff ℝ ∞ v)
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (p : F) (x : E) {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (j : ℕ) {B Q : ℝ} (hQ : 0 ≤ Q)
    (hvj : ∀ i ≤ j + 1, ‖iteratedFDeriv ℝ i v x‖ ≤ Q)
    (hx : ∀ t ∈ Icc 0 b, p + L x + t • v x ∈ S)
    (huJ : ∀ t ∈ Icc 0 b, ∀ i ≤ j + 1,
      ‖iteratedFDeriv ℝ i u (p + L x + t • v x)‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun y => u (p + L y + b • v y) - u (p + L y)) x‖ ≤
      ((j + 1).factorial : ℝ) * B * (1 + Q * 2 ^ (j + 1)) ^ (j + 1) * b := by
  let π := ContinuousLinearMap.fst ℝ E ℝ
  let τ := ContinuousLinearMap.snd ℝ E ℝ
  let Lπ := L.comp π
  let P : E × ℝ → F := fun w => p + Lπ w + τ w • (v ∘ π) w
  let T := P ⁻¹' S
  have hvπ : ContDiff ℝ ∞ (v ∘ π) := hv.comp π.contDiff
  have hP : ContDiff ℝ ∞ P :=
    (contDiff_const.add Lπ.contDiff).add (τ.contDiff.smul hvπ)
  have hT : IsOpen T := hS.preimage hP.continuous
  have hH : ContDiffOn ℝ ∞ (u ∘ P) T :=
    hu.comp hP.contDiffOn (mapsTo_preimage _ _)
  have hxt : ∀ t ∈ Icc 0 b, (x, t) ∈ T := fun t ht => hx t ht
  have hx₀ := hxt 0 ⟨le_rfl, hb⟩
  have hxb := hxt b ⟨hb, le_rfl⟩
  have hslice (t : ℝ) (ht : (x, t) ∈ T) : ContDiffAt ℝ ∞ (fun y => (u ∘ P) (y, t)) x := by
    change ContDiffAt ℝ ∞ ((u ∘ P) ∘ fun y : E => (y, t)) x
    exact ((hH _ ht).contDiffAt (hT.mem_nhds ht)).comp x
      (contDiff_id.prodMk contDiff_const).contDiffAt
  have he := sliceJetSubBound hT hH x hb j
    (((j + 1).factorial : ℝ) * B * (1 + Q * 2 ^ (j + 1)) ^ (j + 1)) hxt
  have hd :
      ‖iteratedFDeriv ℝ j (fun y => u (p + L y + b • v y) - u (p + L y)) x‖ =
        ‖iteratedFDeriv ℝ j (fun w => (u ∘ P) (w, b)) x -
          iteratedFDeriv ℝ j (fun w => (u ∘ P) (w, 0)) x‖ := by
    rw [← fun_iteratedFDeriv_sub_apply ((hslice b hxb).of_le (by simp))
      ((hslice 0 hx₀).of_le (by simp))]
    simp [P, Lπ, π, τ]
  rw [hd]
  apply he
  intro t ht
  refine compJetBound hS hu hP (hx t ht) _ _ _ (huJ t ht) ?_
  intro i hi hin
  have hπ : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [π, Prod.norm_def]
  have hτ : ‖τ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [τ, Prod.norm_def]
  have hLπ := (ContinuousLinearMap.opNorm_comp_le L π).trans (by
    calc
      ‖L‖ * ‖π‖ ≤ 1 * 1 := mul_le_mul hL hπ (norm_nonneg _) zero_le_one
      _ = _ := one_mul _)
  have hfirst : ‖iteratedFDeriv ℝ i (fun w => p + Lπ w) (x, t)‖ ≤ 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun w => p + Lπ w) = fun _ => Lπ from
      funext fun w => (Lπ.hasFDerivAt.const_add p).fderiv]
    cases k with
    | zero => simpa using hLπ
    | succ k => simp [iteratedFDeriv_succ_const]
  have hsnd (k : ℕ) : ‖iteratedFDeriv ℝ k τ (x, t)‖ ≤ 1 := by
    by_cases hk : 0 < k
    · exact (clmJet hk).trans hτ
    · rw [show k = 0 by omega, norm_iteratedFDeriv_zero]
      change |t| ≤ 1
      exact abs_le.mpr ⟨by linarith [ht.1], ht.2.trans hb₁⟩
  have hprod :
      ‖iteratedFDeriv ℝ i (fun w => τ w • (v ∘ π) w) (x, t)‖ ≤ Q * 2 ^ i := by
    refine (norm_iteratedFDeriv_smul_le τ.contDiff hvπ (x, t) (by simp)).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * 1 * Q := by
        apply Finset.sum_le_sum
        intro k _
        gcongr
        · exact hsnd k
        · exact (linearPullbackJet hv π hπ (x, t) _).trans (hvj _ (by omega))
      _ = Q * 2 ^ i := by
        simp only [mul_one, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
          Nat.cast_ofNat]
        ring
  have h1 : 1 ≤ 1 + Q * 2 ^ (j + 1) := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ 1 + Q * 2 ^ i := by
      let f₁ : E × ℝ → F := fun w => p + Lπ w
      let f₂ : E × ℝ → F := fun w => τ w • (v ∘ π) w
      have h₁ : ContDiffAt ℝ (i : ℕ∞ω) f₁ (x, t) :=
        (contDiff_const.add Lπ.contDiff).contDiffAt
      have h₂ : ContDiffAt ℝ (i : ℕ∞ω) f₂ (x, t) :=
        ((τ.contDiff.smul hvπ).of_le (by simp)).contDiffAt
      change ‖iteratedFDeriv ℝ i (f₁ + f₂) (x, t)‖ ≤ _
      rw [iteratedFDeriv_add_apply h₁ h₂]
      exact (norm_add_le _ _).trans (add_le_add hfirst hprod)
    _ ≤ 1 + Q * 2 ^ (j + 1) := by gcongr; norm_num
    _ ≤ _ := le_self_pow₀ h1 (by omega)

public theorem scaleJet (f : E → F) {a : ℝ} (ha : 0 < a) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun z => f (a • z)) x‖ =
      a ^ j * ‖iteratedFDeriv ℝ j f (a • x)‖ := by
  let L : E ≃L[ℝ] E :=
    { toLinearMap := (a • ContinuousLinearMap.id ℝ E).toLinearMap
      invFun := fun z => a⁻¹ • z
      left_inv := fun z => by change a⁻¹ • a • z = z; rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      right_inv := fun z => by change a • a⁻¹ • z = z; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      continuous_toFun := continuous_id.const_smul a
      continuous_invFun := continuous_id.const_smul a⁻¹ }
  have he := L.iteratedFDerivWithin_comp_right f
    (s := univ) uniqueDiffOn_univ (x := x) (mem_univ _) j
  simp only [preimage_univ, iteratedFDerivWithin_univ] at he
  change ‖iteratedFDeriv ℝ j (f ∘ L) x‖ = _
  rw [he]
  have hm : (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap
      (fun _ => L.toContinuousLinearMap) = a ^ j • iteratedFDeriv ℝ j f (L x) := by
    ext v
    change iteratedFDeriv ℝ j f (L x) (fun i => a • v i) =
      a ^ j • iteratedFDeriv ℝ j f (L x) v
    simpa using (iteratedFDeriv ℝ j f (L x)).toMultilinearMap.map_smul_univ (fun _ => a) v
  rw [hm, norm_smul, Real.norm_of_nonneg (pow_nonneg ha.le _)]
  rfl

/-- Apply the graph trace bound with the input and output both in microscopic
coordinates. The physical displacement is bounded in units of the patch weight. -/
public theorem scaledDisplacedTrace {u : F → G} {S : Set F} (hS : IsOpen S)
    (hu : ContDiffOn ℝ ∞ u S) (v : E → F) (hv : ContDiff ℝ ∞ v)
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (p : F) (x : E) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) (j : ℕ) {B Q : ℝ} (hQ : 0 ≤ Q)
    (hvj : ∀ i ≤ j + 1, a ^ i * ‖iteratedFDeriv ℝ i v x‖ ≤ Q)
    (hx : ∀ t ∈ Icc 0 b, p + L x + t • v x ∈ S)
    (huJ : ∀ t ∈ Icc 0 b, ∀ i ≤ j + 1,
      a ^ i * ‖iteratedFDeriv ℝ i u (p + L x + t • v x)‖ ≤ B * a) :
    a ^ j * ‖iteratedFDeriv ℝ j (fun y => u (p + L y + b • v y) - u (p + L y)) x‖ ≤
      ((j + 1).factorial : ℝ) * B * (1 + Q * 2 ^ (j + 1)) ^ (j + 1) * b := by
  let u₁ : F → G := fun z => a⁻¹ • u (a • z)
  let v₁ : E → F := fun z => v (a • z)
  let S₁ : Set F := (fun z : F => a • z) ⁻¹' S
  let x₁ := a⁻¹ • x
  have hS₁ : IsOpen S₁ := hS.preimage (continuous_id.const_smul a)
  have hu₀ : ContDiffOn ℝ ∞ (fun z => u (a • z)) S₁ :=
    hu.comp (contDiff_id.const_smul a).contDiffOn (mapsTo_preimage _ _)
  have hu₁ : ContDiffOn ℝ ∞ u₁ S₁ := hu₀.const_smul a⁻¹
  have hv₁ : ContDiff ℝ ∞ v₁ := hv.comp (contDiff_id.const_smul a)
  have hx₁ : a • x₁ = x := by simp [x₁, smul_smul, ha.ne']
  have hloc (t : ℝ) (ht : t ∈ Icc 0 (b / a)) : a * t ∈ Icc 0 b := by
    refine ⟨mul_nonneg ha.le ht.1, ?_⟩
    simpa [mul_comm a t] using (le_div_iff₀ ha).mp ht.2
  have hpt (t : ℝ) :
      a • (a⁻¹ • p + L x₁ + t • v₁ x₁) = p + L x + (a * t) • v x := by
    simp [smul_add, smul_smul, ha.ne', ← map_smul, hx₁, v₁]
  have hxt (t) (ht : t ∈ Icc 0 (b / a)) : a⁻¹ • p + L x₁ + t • v₁ x₁ ∈ S₁ := by
    change a • (a⁻¹ • p + L x₁ + t • v₁ x₁) ∈ S
    rw [hpt]
    exact hx _ (hloc t ht)
  have hu₁j (t) (ht : t ∈ Icc 0 (b / a)) (i) (hi : i ≤ j + 1) :
      ‖iteratedFDeriv ℝ i u₁ (a⁻¹ • p + L x₁ + t • v₁ x₁)‖ ≤ B := by
    change ‖iteratedFDeriv ℝ i (fun z => a⁻¹ • u (a • z)) _‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply'
      (((hu₀ _ (hxt t ht)).contDiffAt (hS₁.mem_nhds (hxt t ht))).of_le (by simp)),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), scaleJet u ha, hpt]
    exact (mul_le_mul_of_nonneg_left (huJ _ (hloc t ht) i hi) (inv_nonneg.mpr ha.le)).trans_eq
      (by field_simp)
  have he := displacedTrace hS₁ hu₁ v₁ hv₁ L hL (a⁻¹ • p) x₁
    (div_nonneg hb ha.le) ((div_le_iff₀ ha).mpr (by simpa using hba)) j hQ
    (fun i hi => by simpa [v₁, scaleJet v ha, hx₁] using hvj i hi) hxt hu₁j
  let f : E → G := fun y => u (p + L y + b • v y) - u (p + L y)
  have hplaneEq (y : E) : a • (a⁻¹ • p + L y) = p + L (a • y) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, map_smul]
  have hgraphEq (y : E) : a • (a⁻¹ • p + L y + (b / a) • v₁ y) =
      p + L (a • y) + b • v (a • y) := by
    rw [smul_add, hplaneEq, smul_smul, show a * (b / a) = b by field_simp]
  have hform : (fun y => u₁ (a⁻¹ • p + L y + (b / a) • v₁ y) - u₁ (a⁻¹ • p + L y)) =
      fun y => a⁻¹ • f (a • y) := by
    funext y
    simp only [u₁, f, hplaneEq, hgraphEq, smul_sub]
  have hfs : ContDiffAt ℝ ∞ (fun y => f (a • y)) x₁ := by
    have hflat : a⁻¹ • p + L x₁ ∈ S₁ := by
      simpa using hxt 0 ⟨le_rfl, div_nonneg hb ha.le⟩
    have hb₁ : b / a ∈ Icc 0 (b / a) := ⟨div_nonneg hb ha.le, le_rfl⟩
    have hgraph : ContDiffAt ℝ ∞ (fun y => a⁻¹ • p + L y + (b / a) • v₁ y) x₁ :=
      ((contDiff_const.add L.contDiff).add (hv₁.const_smul _)).contDiffAt
    have hplane : ContDiffAt ℝ ∞ (fun y => a⁻¹ • p + L y) x₁ :=
      (contDiff_const.add L.contDiff).contDiffAt
    have hfst := ((hu₀ _ (hxt _ hb₁)).contDiffAt (hS₁.mem_nhds (hxt _ hb₁))).comp x₁ hgraph
    have hsnd := ((hu₀ _ hflat).contDiffAt (hS₁.mem_nhds hflat)).comp x₁ hplane
    convert hfst.sub hsnd using 1
    funext y
    simp only [f, Function.comp_apply, hplaneEq, hgraphEq]
  rw [hform, iteratedFDeriv_const_smul_apply' (hfs.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le), scaleJet f ha, hx₁] at he
  apply le_of_mul_le_mul_left _ (inv_pos.mpr ha)
  exact he.trans_eq (by ring)

end BoundaryLayers.NeumannComparison
