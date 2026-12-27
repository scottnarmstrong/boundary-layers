/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Iterated derivatives along lists of directions, and `JetBound` from them. Expansion paper, Section 6.4. -/

open Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.LayerNext

variable {V V' E E' F G κ ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivatives of `f` along the directions of the list `w`, the last one first. -/
@[expose] public def word (w : List E) (f : E → F) : E → F := w.foldr (fun v g z => fderiv ℝ g z v) f

public theorem word_nil (f : E → F) : word [] f = f := rfl

public theorem word_append (w w' : List E) (f : E → F) : word (w ++ w') f = word w (word w' f) :=
  List.foldr_append

public theorem contDiffOn_dir {O : Set E} (hO : IsOpen O) {f : E → F} (hf : ContDiffOn ℝ ∞ f O) (v : E) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) O :=
  (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

public theorem contDiffOn_word {O : Set E} (hO : IsOpen O) {f : E → F} (hf : ContDiffOn ℝ ∞ f O) (w : List E) :
    ContDiffOn ℝ ∞ (word w f) O := by
  induction w with
  | nil => exact hf
  | cons v w ih => exact contDiffOn_dir hO ih v

public theorem dir_congr {O : Set E} (hO : IsOpen O) {f g : E → F} (h : EqOn f g O) (v : E) :
    EqOn (fun z => fderiv ℝ f z v) (fun z => fderiv ℝ g z v) O := fun z hz => by
  have : f =ᶠ[𝓝 z] g := h.eventuallyEq_of_mem (hO.mem_nhds hz)
  simp only [this.fderiv_eq]

public theorem word_congr {O : Set E} (hO : IsOpen O) {f g : E → F} (h : EqOn f g O) (w : List E) :
    EqOn (word w f) (word w g) O := by
  induction w with
  | nil => exact h
  | cons v w ih => exact dir_congr hO ih v

/-- Two directional derivatives commute. -/
public theorem dir_comm {O : Set E} (hO : IsOpen O) {f : E → F} (hf : ContDiffOn ℝ ∞ f O) (v v' : E) :
    EqOn (fun z => fderiv ℝ (fun x => fderiv ℝ f x v) z v') (fun z => fderiv ℝ (fun x => fderiv ℝ f x v') z v) O := by
  intro z hz
  have hz' : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hO.mem_nhds hz)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hz'.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1 : ∀ u : E, fderiv ℝ (fun x => fderiv ℝ f x u) z = (fderiv ℝ (fderiv ℝ f) z).flip u := fun u => by
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).fderiv
    rw [this]
    ext x
    simp
  have hs : IsSymmSndFDerivAt ℝ f z :=
    (hz'.of_le (m := 2) (by simp)).isSymmSndFDerivAt (by simp)
  simp only [h1, ContinuousLinearMap.flip_apply]
  exact hs v' v

/-- A directional derivative commutes with all derivatives of a list. -/
public theorem word_dir {O : Set E} (hO : IsOpen O) {f : E → F} (hf : ContDiffOn ℝ ∞ f O) (v : E) (w : List E) :
    EqOn (word w fun z => fderiv ℝ f z v) (fun z => fderiv ℝ (word w f) z v) O := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons u w ih =>
    exact (dir_congr hO ih u).trans (dir_comm hO (contDiffOn_word hO hf w) v u)

/-- The derivatives of a composition with a linear map. -/
public theorem word_comp {O : Set E} (hO : IsOpen O) {f : E → F} (hf : ContDiffOn ℝ ∞ f O) (Λ : E' →L[ℝ] E)
    (w : List E') :
    EqOn (word w fun z => f (Λ z)) (fun z => word (w.map Λ) f (Λ z)) (Λ ⁻¹' O) := by
  have hO' : IsOpen (Λ ⁻¹' O) := hO.preimage Λ.continuous
  induction w with
  | nil => exact fun _ _ => rfl
  | cons u w ih =>
    refine (dir_congr hO' ih u).trans fun z hz => ?_
    have hd : DifferentiableAt ℝ (word (w.map Λ) f) (Λ z) :=
      ((contDiffOn_word hO hf _).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have := (hd.hasFDerivAt.comp z Λ.hasFDerivAt).fderiv
    change fderiv ℝ ((word (w.map Λ) f) ∘ Λ) z u = _
    rw [this]
    rfl

public theorem word_add {O : Set E} (hO : IsOpen O) {f g : E → F} (hf : ContDiffOn ℝ ∞ f O)
    (hg : ContDiffOn ℝ ∞ g O) (w : List E) :
    EqOn (word w fun z => f z + g z) (fun z => word w f z + word w g z) O := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons u w ih =>
    refine (dir_congr hO ih u).trans fun z hz => ?_
    have h1 := (((contDiffOn_word hO hf w).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h2 := (((contDiffOn_word hO hg w).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    simp only [(h1.fun_add h2).fderiv]
    rfl

public theorem smoothNear_of_open {O S : Set E} (hO : IsOpen O) (hS : S ⊆ O) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f O) : SmoothNear S f := ⟨O, hO, hS, hf⟩

/-- Directions of norm at most one cost one order each. -/
public theorem jet_word {O S : Set E} (hO : IsOpen O) (hS : S ⊆ O) {f : E → F} (hf : ContDiffOn ℝ ∞ f O)
    {Λ : V →L[ℝ] E} {B : E → ℝ} (w : List V) (hw : ∀ v ∈ w, ‖v‖ ≤ 1) {r : ℕ}
    (h : JetBound Λ (r + w.length) S B f) : JetBound Λ r S B (word (w.map Λ) f) := by
  induction w generalizing r with
  | nil => exact h
  | cons v w ih =>
    have h1 : JetBound Λ (r + 1) S B (word (w.map Λ) f) :=
      ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)) (by rwa [List.length_cons, ← add_assoc, add_right_comm] at h)
    refine (h1.fderiv_apply (smoothNear_of_open hO hS (contDiffOn_word hO hf _)) v).mono fun z hz => ?_
    exact mul_le_of_le_one_left (h1.nonneg hz) (hw v List.mem_cons_self)

/-- Derivatives along a linear map of norm at most one. -/
public theorem jet_line {S : Set E} {f : E → F} {Λ : V →L[ℝ] E} {B : E → ℝ} {r : ℕ} (h : JetBound Λ r S B f)
    (P : V' →L[ℝ] V) (hP : ‖P‖ ≤ 1) {z : E} (hz : z ∈ S) (hf : ContDiffAt ℝ ∞ f z) {n : ℕ} (hn : n ≤ r) :
    ‖iteratedFDeriv ℝ n (fun x => f (z + Λ (P x))) 0‖ ≤ B z := by
  have h1 := h.comp_dir_of_norm_le_one P hP n hn z hz
  rwa [JetBound.norm_iteratedFDeriv_comp_eq hf] at h1

/-- Let the image of every basis vector under `Λ` be the sum of a vector `P a` with `‖a‖ ≤ 1` and of multiples of the
directions `v k` with factors of size at most one. Then bounds for the derivatives along `P` of all derivatives along
the directions `v k` give a `JetBound`. The constant does not depend on `Λ`, `P` and `v`. -/
public theorem jet_of_words [Fintype ι] [Fintype κ] (b : Module.Basis ι ℝ V) (Λ : V →L[ℝ] E) (P : V' →L[ℝ] E)
    (v : κ → E) (a : ι → V') (c : ι → κ → ℝ) (ha : ∀ i, ‖a i‖ ≤ 1) (hc : ∀ i k, |c i k| ≤ 1)
    (hΛ : ∀ i, Λ (b i) = P (a i) + ∑ k, c i k • v k) {O S : Set E} (hO : IsOpen O) (hS : S ⊆ O) {B : E → ℝ}
    (r : ℕ) (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (h : ∀ w : List κ, w.length ≤ r → ∀ z ∈ S, ∀ n ≤ r,
      ‖iteratedFDeriv ℝ n (fun x => word (w.map v) f (z + P x)) 0‖ ≤ B z) :
    JetBound Λ r S (fun z => (JetBound.basisConstant b * (1 + Fintype.card κ)) ^ r * B z) f := by
  have hval : ∀ f : E → F, (∀ w : List κ, w.length ≤ 0 → ∀ z ∈ S, ∀ n ≤ 0,
      ‖iteratedFDeriv ℝ n (fun x => word (w.map v) f (z + P x)) 0‖ ≤ B z) → ∀ z ∈ S, ‖f z‖ ≤ B z := by
    intro f h z hz
    have := h [] le_rfl z hz 0 le_rfl
    simpa [word_nil] using this
  have hb1 : 1 ≤ JetBound.basisConstant b := JetBound.one_le_basisConstant b
  have hκ : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hK1 : 1 ≤ JetBound.basisConstant b * (1 + Fintype.card κ) := one_le_mul_of_one_le_of_one_le hb1 (by linarith)
  induction r generalizing f with
  | zero =>
    refine JetBound.zero_order_iff.2 fun z hz => ?_
    rw [pow_zero, one_mul]
    exact hval f h z hz
  | succ r ih =>
    set K := JetBound.basisConstant b * (1 + Fintype.card κ) with hK
    have hv0 : ∀ z ∈ S, ‖f z‖ ≤ B z := hval f fun w hw z hz n hn =>
      h w (hw.trans (Nat.zero_le _)) z hz n (hn.trans (Nat.zero_le _))
    have hB : ∀ z ∈ S, 0 ≤ B z := fun z hz => (norm_nonneg _).trans (hv0 z hz)
    have hsm : ∀ u : E, SmoothNear S fun z => fderiv ℝ f z u := fun u =>
      smoothNear_of_open hO hS (contDiffOn_dir hO hf u)
    -- the directions `v k`
    have hk : ∀ k, JetBound Λ r S (fun z => K ^ r * B z) fun z => fderiv ℝ f z (v k) := by
      intro k
      refine ih _ (contDiffOn_dir hO hf _) fun w hw z hz n hn => ?_
      have := h (w ++ [k]) (by simpa using hw) z hz n (hn.trans (Nat.le_succ _))
      rwa [List.map_append, word_append] at this
    -- the directions along `P`
    have hp : ∀ i, JetBound Λ r S (fun z => K ^ r * B z) fun z => fderiv ℝ f z (P (a i)) := by
      intro i
      refine ih _ (contDiffOn_dir hO hf _) fun w hw z hz n hn => ?_
      have hz' : ContDiffAt ℝ ∞ (word (w.map v) f) z :=
        (contDiffOn_word hO hf _).contDiffAt (hO.mem_nhds (hS hz))
      have hcont : Tendsto (fun x => z + P x) (𝓝 0) (𝓝 z) := by
        have := (P.continuous.const_add z).tendsto (0 : V')
        simpa using this
      have hg : ContDiffAt ℝ ∞ (fun x => word (w.map v) f (z + P x)) 0 := by
        have h0 : ContDiffAt ℝ ∞ (word (w.map v) f) (z + P 0) := by rwa [map_zero, add_zero]
        exact h0.comp (0 : V') (contDiffAt_const.add P.contDiff.contDiffAt)
      have he : (fun x => word (w.map v) (fun z => fderiv ℝ f z (P (a i))) (z + P x)) =ᶠ[𝓝 0]
          fun x => fderiv ℝ (fun x => word (w.map v) f (z + P x)) x (a i) := by
        filter_upwards [hcont.eventually (hO.mem_nhds (hS hz))] with x hx
        rw [word_dir hO hf _ _ hx]
        have hd : DifferentiableAt ℝ (word (w.map v) f) (z + P x) :=
          ((contDiffOn_word hO hf _).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
        have := (hd.hasFDerivAt.comp x (P.hasFDerivAt.const_add z)).fderiv
        change _ = fderiv ℝ ((word (w.map v) f) ∘ fun x => z + P x) x (a i)
        rw [this]
        rfl
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
      refine (norm_iteratedFDeriv_clm_apply_const
        (hg.fderiv_right (m := (n : ℕ∞ω)) (by exact_mod_cast le_top)) le_rfl).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans
        (h w (hw.trans (Nat.le_succ _)) z hz (n + 1) (Nat.succ_le_succ hn))
    have hall : ∀ i, JetBound Λ r S (fun z => (1 + Fintype.card κ) * (K ^ r * B z))
        fun z => fderiv ℝ f z (Λ (b i)) := by
      intro i
      have h1 := JetBound.finset_sum Finset.univ (fun k _ => (hk k).const_smul (hsm (v k)) (c i k))
        fun k _ => (hsm (v k)).clm_comp (c i k • ContinuousLinearMap.id ℝ F)
      have h2 := (hp i).add h1 (hsm _)
        (SmoothNear.finset_sum Finset.univ fun k _ => (hsm (v k)).clm_comp (c i k • ContinuousLinearMap.id ℝ F))
      have e : (fun z => fderiv ℝ f z (Λ (b i))) =
          fun z => fderiv ℝ f z (P (a i)) + ∑ k, c i k • fderiv ℝ f z (v k) := by
        funext z
        rw [hΛ i, map_add, map_sum]
        simp only [map_smul]
      rw [e]
      refine h2.mono fun z hz => ?_
      have hKB : 0 ≤ K ^ r * B z := mul_nonneg (pow_nonneg (by linarith) _) (hB z hz)
      have : ∑ k, |c i k| * (K ^ r * B z) ≤ ∑ _k : κ, K ^ r * B z :=
        Finset.sum_le_sum fun k _ => mul_le_of_le_one_left hKB (hc i k)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith
    have h0 : JetBound Λ 0 S (fun z => (1 + Fintype.card κ) * (K ^ r * B z)) f := by
      refine JetBound.zero_order_iff.2 fun z hz => (hv0 z hz).trans ?_
      have h1 : B z ≤ K ^ r * B z := le_mul_of_one_le_left (hB z hz) (one_le_pow₀ hK1)
      exact h1.trans (le_mul_of_one_le_left ((hB z hz).trans h1) (by linarith))
    refine (JetBound.succ_of_fderiv b h0 hall (smoothNear_of_open hO hS hf)).mono fun z _ => le_of_eq ?_
    rw [pow_succ, hK]
    ring

end BoundaryLayers.LayerNext
