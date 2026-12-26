/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Calculus
public import BoundaryLayers.Defs.Found.Shared
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.WeakBridge
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Bounds for the scaled volume and flux data. SLN L8610–8629 and L8667–8674. -/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.LocalPointwise

variable {d m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth data on a neighborhood, with derivative bounds on the indicated side. -/
@[expose] public def JetControl (k : ℕ) (a : ℝ) (S : Set (Point d)) (C : ℝ) (u : Point d → F) : Prop :=
  SmoothNear S u ∧ ScaledDerivBound k a S C u

namespace JetControl

variable {k : ℕ} {a B C : ℝ} {S : Set (Point d)} {u v : Point d → F}

public theorem mono (h : JetControl k a S C u) {l : ℕ} {b N : ℝ} {T : Set (Point d)}
    (hl : l ≤ k) (hb : 0 ≤ b) (hba : b ≤ a) (hTS : T ⊆ S) (hCN : C ≤ N) :
    JetControl l b T N u := by
  obtain ⟨U, ho, hSU, hu⟩ := h.1
  exact ⟨⟨U, ho, hTS.trans hSU, hu⟩, fun i hi x hx =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hba _) (norm_nonneg _)).trans
      ((h.2 i (hi.trans hl) x (hTS hx)).trans hCN)⟩

public theorem smoothAt (h : JetControl k a S C u) {x : Point d} (hx : x ∈ S) :
    ContDiffAt ℝ ∞ u x := by
  obtain ⟨U, ho, hSU, hu⟩ := h.1
  exact hu.contDiffAt (ho.mem_nhds (hSU hx))

public theorem zero : JetControl k a S 0 (0 : Point d → F) :=
  ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, by
    intro i hi x hx
    simp⟩

public theorem add (ha : 0 ≤ a) (hu : JetControl k a S B u) (hv : JetControl k a S C v) :
    JetControl k a S (B + C) (u + v) := by
  obtain ⟨U, hU, hSU, huU⟩ := hu.1
  obtain ⟨V, hV, hSV, hvV⟩ := hv.1
  refine ⟨⟨U ∩ V, hU.inter hV, subset_inter hSU hSV,
    (huU.mono inter_subset_left).add (hvV.mono inter_subset_right)⟩, ?_⟩
  intro i hi x hx
  rw [iteratedFDeriv_add_apply ((hu.smoothAt hx).of_le (by simp))
    ((hv.smoothAt hx).of_le (by simp))]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg ha _)).trans
    (by rw [mul_add]; exact add_le_add (hu.2 i hi x hx) (hv.2 i hi x hx))

public theorem const_smul (c : ℝ) (hu : JetControl k a S B u) :
    JetControl k a S (|c| * B) (c • u) := by
  obtain ⟨U, hU, hSU, huU⟩ := hu.1
  refine ⟨⟨U, hU, hSU, huU.const_smul c⟩, ?_⟩
  intro i hi x hx
  rw [iteratedFDeriv_const_smul_apply ((hu.smoothAt hx).of_le (by simp)),
    norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu.2 i hi x hx) (abs_nonneg _)

public theorem sub (ha : 0 ≤ a) (hu : JetControl k a S B u) (hv : JetControl k a S C v) :
    JetControl k a S (B + C) (u - v) := by
  simpa [sub_eq_add_neg] using hu.add ha (hv.const_smul (-1))

public theorem sum {ι : Type*} (ha : 0 ≤ a) (s : Finset ι) (U : ι → Point d → F)
    (N : ι → ℝ) (hU : ∀ i ∈ s, JetControl k a S (N i) (U i)) :
    JetControl k a S (∑ i ∈ s, N i) (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : JetControl k a S 0 (0 : Point d → F))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hU i (Finset.mem_insert_self ..)).add ha
      (ih fun j hj => hU j (Finset.mem_insert_of_mem hj))

public theorem smul {v : Point d → ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hv : JetControl k a S B v) (hu : JetControl k a S C u) :
    JetControl k a S (2 ^ k * B * C) (fun x => v x • u x) := by
  obtain ⟨U, hU, hSU, huU⟩ := hu.1
  obtain ⟨V, hV, hSV, hvV⟩ := hv.1
  refine ⟨⟨U ∩ V, hU.inter hV, subset_inter hSU hSV,
    (hvV.mono inter_subset_right).smul (huU.mono inter_subset_left)⟩, ?_⟩
  intro i hi x hx
  have hC := (by positivity : 0 ≤ a ^ 0 * ‖iteratedFDeriv ℝ 0 u x‖).trans
    (hu.2 0 (Nat.zero_le _) x hx)
  exact (scaled_smul_at ha hB ((hv.smoothAt hx).of_le (by simp))
    ((hu.smoothAt hx).of_le (by simp)) (fun j hj => hv.2 j (hj.trans hi) x hx)
    (fun j hj => hu.2 j (hj.trans hi) x hx)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hB) hC)

public theorem linear (ha : 0 ≤ a) (L : F →L[ℝ] G) (hu : JetControl k a S B u) :
    JetControl k a S (‖L‖ * B) (L ∘ u) := by
  obtain ⟨U, hU, hSU, huU⟩ := hu.1
  exact ⟨⟨U, hU, hSU, L.contDiff.comp_contDiffOn huU⟩, fun i hi x hx =>
    scaled_linear_at L ha ((hu.smoothAt hx).of_le (by simp)) (hu.2 i hi x hx)⟩

public theorem deriv (ha : 0 < a) (i : Fin d) (hu : JetControl (k + 1) a S B u) :
    JetControl k a S (a⁻¹ * B) (derivCoord i u) := by
  obtain ⟨U, hU, hSU, huU⟩ := hu.1
  refine ⟨⟨U, hU, hSU, (huU.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩, ?_⟩
  exact fun j hj x hx => scaled_derivCoord_at i ha ((hu.smoothAt hx).of_le (by simp))
    (hu.2 (j + 1) (Nat.succ_le_succ hj) x hx)

public theorem pull {e : ℕ} {T : Set (Point e)} {Φ : Point e → Point d} {b K : ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hmap : MapsTo Φ T S) (ha : 0 < a) (hb : 0 < b)
    (hK : 1 ≤ K)
    (hscale : ∀ i, 0 < i → i ≤ k → ∀ x ∈ T,
      b ^ i * ‖iteratedFDeriv ℝ i Φ x‖ ≤ a * K)
    (hu : JetControl k a S C u) :
    JetControl k b T (k.factorial * C * K ^ k) (u ∘ Φ) := by
  obtain ⟨U, hU, hSU, huU⟩ := hu.1
  refine ⟨⟨Φ ⁻¹' U, hΦ.continuous.isOpen_preimage U hU, fun _ hx => hSU (hmap hx),
    huU.comp hΦ.contDiffOn (fun _ hx => hx)⟩, ?_⟩
  intro i hi x hx
  have hC : 0 ≤ C := (by positivity : 0 ≤ a ^ 0 * ‖iteratedFDeriv ℝ 0 u (Φ x)‖).trans
    (hu.2 0 (Nat.zero_le _) _ (hmap hx))
  refine (scaled_comp ha hb hK (hΦ.contDiffAt.of_le (by simp))
    ((hu.smoothAt (hmap hx)).of_le (by simp)) (fun j hj => hu.2 j (hj.trans hi) _ (hmap hx))
    (fun j hj hji => hscale j hj (hji.trans hi) x hx)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hC)
    (pow_le_pow_right₀ hK hi) (by positivity) (by positivity)

public theorem const (v : F) : JetControl k a S ‖v‖ (fun _ => v) := by
  refine ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun i hi x hx => ?_⟩
  cases i with
  | zero => simp
  | succ i => simp [iteratedFDeriv_succ_const]

public theorem coord {ι : Type*} [Fintype ι] {w : Point d → Vec ι}
    (ha : 0 ≤ a) (h : JetControl k a S B w) (i : ι) :
    JetControl k a S B (fun x => w x i) := by
  let L : Vec ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact PiLp.norm_apply_le z i
  refine ⟨(h.linear ha L).1, fun j hj x hx => ?_⟩
  have hB : 0 ≤ B := (by positivity : 0 ≤ a ^ 0 * ‖iteratedFDeriv ℝ 0 w x‖).trans
    (h.2 0 (Nat.zero_le _) x hx)
  exact ((h.linear ha L).2 j hj x hx).trans (mul_le_of_le_one_left hB hL)

public theorem vec {ι : Type*} [Fintype ι] (ha : 0 ≤ a) (f : ι → Point d → ℝ)
    (h : ∀ i, JetControl k a S B (f i)) :
    JetControl k a S ((Fintype.card ι : ℝ) * B) (fun x => BoundaryLayers.vec fun i => f i x) := by
  classical
  let e := fun i : ι => (EuclideanSpace.single i (1 : ℝ))
  have he (i : ι) : ‖e i‖ = 1 := by simp [e]
  have heq : (fun x => BoundaryLayers.vec fun i => f i x) =
      ∑ i, fun x => f i x • e i := by
    funext x
    ext i
    rw [Finset.sum_apply]
    change f i x = (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i) (∑ j, f j x • e j)
    rw [map_sum]
    simp [e, mul_ite]
  rw [heq]
  have hh := sum ha Finset.univ (fun i x => f i x • e i) (fun _ => B) fun i _ => by
    let L : ℝ →L[ℝ] Vec ι := (ContinuousLinearMap.id ℝ ℝ).smulRight (e i)
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      change ‖z • e i‖ ≤ 1 * ‖z‖
      rw [norm_smul, he, mul_one, one_mul]
    refine ⟨((h i).linear ha L).1, ?_⟩
    exact fun j hj x hx => by
      have hB : 0 ≤ B := (by positivity : 0 ≤ a ^ 0 * ‖iteratedFDeriv ℝ 0 (f i) x‖).trans
        ((h i).2 0 (Nat.zero_le _) x hx)
      exact (((h i).linear ha L).2 j hj x hx).trans (mul_le_of_le_one_left hB hL)
  simpa [nsmul_eq_mul] using hh

end JetControl

public theorem smoothNear_flux_of_rows {S : Set (Point d)} {G : FluxField d m}
    (h : ∀ i, SmoothNear S (fluxRow G i)) : SmoothNear S G := by
  choose U hU hSU hGU using h
  refine ⟨⋂ i, U i, isOpen_iInter_of_finite hU, fun x hx => mem_iInter.mpr
    (fun i => hSU i hx), contDiffOn_euclidean.mpr fun i => ?_⟩
  exact (contDiffOn_euclidean.mp (hGU i.1) i.2).mono (iInter_subset U i.1)

public theorem smoothNear_coefficient_flux {S : Set (Point d)} {A : Coeff d m} {u : Field d m}
    (hA : SmoothCoeffNear S A) (hu : SmoothNear S u) :
    SmoothNear S (actOnGradient A (gradVec u)) := by
  obtain ⟨V, hV, hSV, huV⟩ := hu
  choose U hU hSU hAU using hA
  let T := V ∩ ⋂ i, ⋂ j, ⋂ α, ⋂ β, U i j α β
  have hT : IsOpen T := hV.inter <| isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun α =>
    isOpen_iInter_of_finite (hU i j α)
  have hd := contDiffOn_gradVec hT (huV.mono (show T ⊆ V from inter_subset_left))
  have hST : S ⊆ T := by
    intro x hx
    refine ⟨hSV hx, ?_⟩
    simp only [mem_iInter]
    exact fun i j α β => hSU i j α β hx
  refine ⟨T, hT, hST, contDiffOn_euclidean.mpr fun i => ?_⟩
  change ContDiffOn ℝ ∞
    (fun x => ∑ j, ∑ β, A x i.1 j i.2 β * gradVec u x (j, β)) T
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    ((hAU i.1 j i.2 β).mono fun x hx => by
      have h := hx.2
      simp only [mem_iInter] at h
      exact h i.1 j i.2 β).mul (contDiffOn_euclidean.mp hd (j, β))

/-- Bounds on the row flux of a Dirichlet lift. -/
public theorem dirichlet_rows {S : Set (Point d)} {A : Coeff d m} {g : Field d m}
    {k : ℕ} {a M B : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hA : SmoothCoeffNear S A) (hAb : ScaledCoeffBound k a S M A)
    (hg : JetControl (k + 1) a S B g) (i : Fin d) :
    JetControl k a S ((m : ℝ) * ((d : ℝ) * ((m : ℝ) * (2 ^ k * M * (a⁻¹ * B)))))
      (fluxRow (-actOnGradient A (gradVec g)) i) := by
  let f := fun α : Fin m => ∑ j, ∑ β, fun x : Point d => A x i j α β * derivCoord j g x β
  have hf (α : Fin m) : JetControl k a S ((d : ℝ) * ((m : ℝ) * (2 ^ k * M * (a⁻¹ * B)))) (f α) := by
    have hterm (j : Fin d) (β : Fin m) :
        JetControl k a S (2 ^ k * M * (a⁻¹ * B))
          (fun x => A x i j α β * derivCoord j g x β) :=
      JetControl.smul ha hM ⟨hA i j α β, hAb i j α β⟩ ((hg.deriv ha j).coord ha.le β)
    simpa [f, nsmul_eq_mul] using JetControl.sum ha.le Finset.univ _ _ (fun j _ =>
      JetControl.sum ha.le Finset.univ _ _ (fun β _ => hterm j β))
  have h := JetControl.vec ha.le f hf
  have heq : fluxRow (-actOnGradient A (gradVec g)) i =
      -(fun x => BoundaryLayers.vec fun α => f α x) := by
    funext x
    ext α
    simp [f, fluxRow, actOnGradient, gradVec, BoundaryLayers.vec, PiLp.neg_apply]
  rw [heq]
  simpa using h.const_smul (-1)

/-- Divergence takes one power of the physical scale. -/
public theorem div_bound {S : Set (Point d)} {G : FluxField d m} {k : ℕ} {a B : ℝ}
    (ha : 0 < a) (hG : ∀ i, JetControl (k + 1) a S B (fluxRow G i)) :
    JetControl k a S ((d : ℝ) * (a⁻¹ * B)) (fluxDiv G) := by
  rw [show fluxDiv G = ∑ i, derivCoord i (fluxRow G i) from
    funext fun x => (Finset.sum_apply x Finset.univ _).symm]
  simpa [nsmul_eq_mul] using
    JetControl.sum ha.le Finset.univ _ _ (fun i _ => (hG i).deriv ha i)

/-- The transported rows have one net factor of the chart scale. -/
public theorem pull_flux_rows {S T : Set (Point d)} {G : FluxField d m}
    {k : ℕ} {a B K : ℝ} {Φ Ψ : Point d → Point d}
    (ha : 0 < a) (hK : 1 ≤ K) (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hmap : MapsTo Φ T S)
    (hscale : ∀ i, 0 < i → i ≤ k + 1 → ∀ x ∈ T,
      ‖iteratedFDeriv ℝ i Φ x‖ ≤ a * K ∧
      a ^ i * ‖iteratedFDeriv ℝ i Ψ (Φ x)‖ ≤ K)
    (hG : ∀ i, JetControl k a S B (fluxRow G i)) (i : Fin d) :
    let C := (d : ℝ) * (2 ^ k * (k.factorial * K ^ k) ^ 2 * K)
    JetControl k 1 T (C * a * B) (fluxRow (patchPullFlux a Φ Ψ G) i) := by
  dsimp only
  have hforward (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) (x : Point d) (hx : x ∈ T) :
      (1 : ℝ) ^ j * ‖iteratedFDeriv ℝ j Φ x‖ ≤ a * K := by
    simpa only [one_pow, one_mul] using (hscale j hj (by omega) x hx).1
  have hψ (j : Fin d) : JetControl k a (Φ '' T) (a⁻¹ * K) (derivCoord j Ψ) := by
    refine ⟨⟨univ, isOpen_univ, subset_univ _,
      ((hΨ.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)).clm_apply contDiffOn_const)⟩, ?_⟩
    intro l hl x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact scaled_derivCoord_at j ha (hΨ.contDiffAt.of_le (by simp))
      (hscale (l+1) (by omega) (by omega) y hy).2
  have hrow (j : Fin d) := (hG j).pull hΦ hmap ha (by norm_num : (0 : ℝ) < 1) hK hforward
  have hentry (j : Fin d) :=
    ((hψ j).coord ha.le i).pull hΦ (fun x hx => mem_image_of_mem Φ hx)
      ha (by norm_num : (0 : ℝ) < 1) hK hforward
  have hterm (j : Fin d) := (hentry j).smul (by norm_num : (0 : ℝ) < 1)
    (by positivity : 0 ≤ k.factorial * (a⁻¹ * K) * K ^ k) (hrow j)
  have h := (JetControl.sum zero_le_one Finset.univ _ _ (fun j _ => hterm j)).const_smul (a ^ 2)
  have heq : fluxRow (patchPullFlux a Φ Ψ G) i =
      a ^ 2 • ∑ j, fun z => derivCoord j Ψ (Φ z) i • fluxRow G j (Φ z) := by
    funext z
    ext α
    change a ^ 2 * (∑ j, derivCoord j Ψ (Φ z) i * G (Φ z) (j, α)) =
      a ^ 2 * (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) α)
        ((∑ j, fun z => derivCoord j Ψ (Φ z) i • fluxRow G j (Φ z)) z)
    rw [Finset.sum_apply, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  rw [heq]
  have hconst : |a ^ 2| * (∑ _ : Fin d, (2 : ℝ) ^ k *
        (k.factorial * (a⁻¹ * K) * K ^ k) * (k.factorial * B * K ^ k)) =
      (d : ℝ) * (2 ^ k * (k.factorial * K ^ k) ^ 2 * K) * a * B := by
    simp only [abs_of_nonneg (sq_nonneg a), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  simpa only [hconst, Function.comp_def] using h

end BoundaryLayers.LocalPointwise
