/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Stages.Basic
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Iterated coordinate derivatives in the slow variable and the phase, and their relation with `JetBound`.
Expansion paper, Section 7. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Stages

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coordinate direction: `inl` is slow, `inr` is fast. -/
@[expose] public def dir : Fin d ⊕ Fin d → Point d × Point d :=
  Sum.elim (fun a => (basis a, 0)) fun b => (0, basis b)

/-- The derivatives in the directions of the list, the first letter applied last. -/
@[expose] public def words : List (Fin d ⊕ Fin d) → (Point d × Point d → F) → Point d × Point d → F
  | [], h => h
  | a :: l, h => fun z => fderiv ℝ (words l h) z (dir a)

/-- The number of slow letters. -/
@[expose] public def slowCount (l : List (Fin d ⊕ Fin d)) : ℕ := l.countP fun a => a.isLeft

public theorem slowCount_inl (a : Fin d) (l : List (Fin d ⊕ Fin d)) : slowCount (Sum.inl a :: l) = slowCount l + 1 :=
  List.countP_cons_of_pos rfl

public theorem slowCount_inr (b : Fin d) (l : List (Fin d ⊕ Fin d)) : slowCount (Sum.inr b :: l) = slowCount l :=
  List.countP_cons_of_neg (by simp)

public theorem words_append (a b : List (Fin d ⊕ Fin d)) (h : Point d × Point d → F) :
    words (a ++ b) h = words a (words b h) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    funext z
    change fderiv ℝ (words (a ++ b) h) z (dir x) = fderiv ℝ (words a (words b h)) z (dir x)
    rw [ih]

variable {U : Set (Point d × Point d)} {h h' : Point d × Point d → F}

public theorem contDiffOn_words (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (l : List (Fin d ⊕ Fin d)) :
    ContDiffOn ℝ ∞ (words l h) U := by
  induction l with
  | nil => exact hh
  | cons a l ih => exact (ih.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem differentiableAt_words (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (l : List (Fin d ⊕ Fin d))
    {z : Point d × Point d} (hz : z ∈ U) : DifferentiableAt ℝ (words l h) z :=
  ((contDiffOn_words hU hh l).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)

public theorem words_congr (hU : IsOpen U) (he : EqOn h h' U) (l : List (Fin d ⊕ Fin d)) :
    EqOn (words l h) (words l h') U := by
  induction l with
  | nil => exact he
  | cons a l ih =>
    intro z hz
    change fderiv ℝ (words l h) z (dir a) = fderiv ℝ (words l h') z (dir a)
    rw [(ih.eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq]

private theorem words_swap (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (a b : Fin d ⊕ Fin d)
    (l : List (Fin d ⊕ Fin d)) : EqOn (words (a :: b :: l) h) (words (b :: a :: l) h) U := by
  intro z hz
  have hu := contDiffOn_words hU hh l
  have hat := hu.contDiffAt (hU.mem_nhds hz)
  have hd : DifferentiableAt ℝ (fderiv ℝ (words l h)) z :=
    (hat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ v w : Point d × Point d, fderiv ℝ (fun y => fderiv ℝ (words l h) y w) z v =
      fderiv ℝ (fderiv ℝ (words l h)) z v w := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  have hsym : IsSymmSndFDerivAt ℝ (words l h) z :=
    hat.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  change fderiv ℝ (fun y => fderiv ℝ (words l h) y (dir b)) z (dir a) =
    fderiv ℝ (fun y => fderiv ℝ (words l h) y (dir a)) z (dir b)
  rw [key, key]
  exact hsym (dir a) (dir b)

public theorem words_perm (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) {l l' : List (Fin d ⊕ Fin d)}
    (hp : l.Perm l') : EqOn (words l h) (words l' h) U := by
  induction hp with
  | nil => exact fun _ _ => rfl
  | cons a _ ih =>
    intro z hz
    exact congrArg (fun L : Point d × Point d →L[ℝ] F => L (dir a))
      (ih.eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq
  | swap a b l => exact words_swap hU hh b a l
  | trans _ _ ih ih' => exact ih.trans ih'

public theorem words_add (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hh' : ContDiffOn ℝ ∞ h' U)
    (l : List (Fin d ⊕ Fin d)) : EqOn (words l fun z => h z + h' z) (fun z => words l h z + words l h' z) U := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    intro z hz
    change fderiv ℝ (words l fun z => h z + h' z) z (dir a) =
      fderiv ℝ (words l h) z (dir a) + fderiv ℝ (words l h') z (dir a)
    rw [(ih.eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq,
      fderiv_fun_add (differentiableAt_words hU hh l hz) (differentiableAt_words hU hh' l hz)]
    rfl

public theorem words_neg (l : List (Fin d ⊕ Fin d)) (h : Point d × Point d → F) :
    (words l fun z => -h z) = fun z => -words l h z := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext z
    change fderiv ℝ (words l fun z => -h z) z (dir a) = -fderiv ℝ (words l h) z (dir a)
    rw [ih, fderiv_fun_neg]
    rfl

public theorem words_sum (hU : IsOpen U) {ι : Type*} (s : Finset ι) {f : ι → Point d × Point d → F}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (l : List (Fin d ⊕ Fin d)) :
    EqOn (words l fun z => ∑ i ∈ s, f i z) (fun z => ∑ i ∈ s, words l (f i) z) U := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    intro z hz
    change fderiv ℝ (words l fun z => ∑ i ∈ s, f i z) z (dir a) = ∑ i ∈ s, fderiv ℝ (words l (f i)) z (dir a)
    rw [(ih.eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq,
      fderiv_fun_sum fun i _ => differentiableAt_words hU (hf i) l hz, _root_.sum_apply]

/-- Every list can be sorted into fast letters followed by slow letters. -/
public theorem exists_sorted (l : List (Fin d ⊕ Fin d)) : ∃ xs ys : List (Fin d),
    l.Perm (ys.map Sum.inr ++ xs.map Sum.inl) ∧ xs.length = slowCount l ∧ ys.length + xs.length = l.length := by
  induction l with
  | nil => exact ⟨[], [], List.Perm.refl _, rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨xs, ys, hp, h1, h2⟩ := ih
    cases a with
    | inl a =>
      refine ⟨a :: xs, ys, (hp.cons _).trans ?_, ?_, ?_⟩
      · exact List.perm_middle.symm
      · rw [slowCount_inl, List.length_cons, h1]
      · simp only [List.length_cons]
        omega
    | inr b =>
      refine ⟨xs, b :: ys, hp.cons _, ?_, ?_⟩
      · rw [slowCount_inr, h1]
      · simp only [List.length_cons]
        omega

/-- Fast derivatives are the derivatives of the slice. -/
public theorem cellDerivs_slice (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) {x : Point d} (hx : ∀ y, (x, y) ∈ U)
    (ys : List (Fin d)) : cellDerivs ys (fun y => h (x, y)) = fun y => words (ys.map Sum.inr) h (x, y) := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
    funext y
    change fderiv ℝ (cellDerivs ys fun y => h (x, y)) y (basis b) =
      fderiv ℝ (words (ys.map Sum.inr) h) (x, y) (0, basis b)
    rw [ih]
    have hd := (differentiableAt_words hU hh (ys.map Sum.inr) (hx y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    exact congrArg (fun L : Point d →L[ℝ] F => L (basis b)) hd.fderiv

private theorem words_eq_iteratedFDeriv (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (l : List (Fin d ⊕ Fin d)) :
    ∀ z ∈ U, words l h z = iteratedFDeriv ℝ l.length h z fun k => dir (l.get k) := by
  induction l with
  | nil => exact fun z _ => rfl
  | cons a l ih =>
    intro z hz
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length h) z :=
      ((hh.contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right (m := 1) (i := l.length)
        (by exact_mod_cast le_top)).differentiableAt one_ne_zero
    change _ = iteratedFDeriv ℝ (l.length + 1) h z fun k => dir ((a :: l).get k)
    rw [hd.iteratedFDeriv_succ_apply_left']
    change fderiv ℝ (words l h) z (dir a) =
      fderiv ℝ (fun y => iteratedFDeriv ℝ l.length h y fun k => dir (l.get k)) z (dir a)
    rw [(show words l h =ᶠ[𝓝 z] fun y => iteratedFDeriv ℝ l.length h y fun k => dir (l.get k) from
      EqOn.eventuallyEq_of_mem ih (hU.mem_nhds hz)).fderiv_eq]

private theorem prod_weights (s : ℝ) (l : List (Fin d ⊕ Fin d)) :
    ∏ k : Fin l.length, (if (l.get k).isLeft then s⁻¹ else 1) = (s ^ slowCount l)⁻¹ := by
  induction l with
  | nil => simp [slowCount]
  | cons a l ih =>
    change ∏ k : Fin (l.length + 1), (if ((a :: l).get k).isLeft then s⁻¹ else 1) = _
    rw [Fin.prod_univ_succ]
    have : ∏ k : Fin l.length, (if ((a :: l).get k.succ).isLeft then s⁻¹ else 1) = (s ^ slowCount l)⁻¹ := ih
    rw [this]
    cases a with
    | inl a =>
      rw [slowCount_inl, pow_succ, mul_inv, mul_comm]
      rfl
    | inr b =>
      rw [slowCount_inr]
      exact one_mul _

/-- A bound with the slow length `s` bounds every coordinate derivative. -/
public theorem norm_words_le (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) {s B : ℝ} (hs : 0 < s) {r : ℕ}
    {S : Set (Point d × Point d)} (hj : JetBound (slowScale d (Point d) s) r S (fun _ => B) h)
    {z : Point d × Point d} (hz : z ∈ U) (hzS : z ∈ S) {l : List (Fin d ⊕ Fin d)} (hl : l.length ≤ r) :
    ‖words l h z‖ ≤ B / s ^ slowCount l := by
  set v : Fin l.length → Point d × Point d := fun k =>
    Sum.elim (fun a => (s⁻¹ • basis a, 0)) (fun b => (0, basis b)) (l.get k) with hv
  have h1 : words l h z = ((iteratedFDeriv ℝ l.length h z).compContinuousLinearMap
      fun _ => slowScale d (Point d) s) v := by
    rw [words_eq_iteratedFDeriv hU hh l z hz, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext k
    simp only [hv]
    cases l.get k with
    | inl a => simp [dir, slowScale, smul_smul, mul_inv_cancel₀ hs.ne']
    | inr b => simp [dir, slowScale]
  have h2 : ∀ k, ‖v k‖ = if (l.get k).isLeft then s⁻¹ else 1 := by
    intro k
    simp only [hv]
    cases l.get k with
    | inl a => simp [Prod.norm_def, norm_smul, basis, abs_of_pos hs, hs.le]
    | inr b => simp [Prod.norm_def, basis]
  rw [h1]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [Finset.prod_congr rfl fun k _ => h2 k, prod_weights, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hj _ hl z hzS) (pow_nonneg hs.le _)

private def pairBasis (d : ℕ) : Module.Basis (Fin d ⊕ Fin d) ℝ (Point d × Point d) :=
  (PiLp.basisFun 2 ℝ (Fin d)).prod (PiLp.basisFun 2 ℝ (Fin d))

private theorem pairBasis_apply (a : Fin d ⊕ Fin d) : pairBasis d a = dir a := by
  cases a with
  | inl a => simp [pairBasis, dir, basis, Module.Basis.prod_apply]
  | inr b => simp [pairBasis, dir, basis, Module.Basis.prod_apply]

/-- Bounds of all coordinate derivatives give a bound with the slow length `s`, with a constant which depends only on
the dimension and the order. -/
public theorem exists_jetBound_of_words (d r : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set (Point d × Point d))
      (h : Point d × Point d → F), IsOpen U → ContDiffOn ℝ ∞ h U → ∀ (x : Point d), (∀ y, (x, y) ∈ U) →
      ∀ (s M : ℝ), 0 < s → 0 ≤ M →
      (∀ l : List (Fin d ⊕ Fin d), l.length ≤ r → ∀ y, ‖words l h (x, y)‖ ≤ M / s ^ slowCount l) →
      JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ) (fun _ => c * M) h := by
  set c0 := JetBound.basisConstant (pairBasis d) with hc0
  have hc1 : 1 ≤ c0 := JetBound.one_le_basisConstant _
  refine ⟨c0 ^ r, one_le_pow₀ hc1, ?_⟩
  intro F _ _ U h hU hh x hx s M hs hM hw
  have hmem : ∀ z ∈ ({x} : Set (Point d)) ×ˢ (univ : Set (Point d)), z ∈ U := by
    rintro ⟨a, y⟩ ⟨ha, -⟩
    have ha' : a = x := ha
    rw [ha']
    exact hx y
  have hsm : ∀ l : List (Fin d ⊕ Fin d), SmoothNear ({x} ×ˢ univ) (words l h) :=
    fun l => ⟨U, hU, hmem, contDiffOn_words hU hh l⟩
  have key : ∀ n (l : List (Fin d ⊕ Fin d)), n + l.length ≤ r →
      JetBound (slowScale d (Point d) s) n ({x} ×ˢ univ) (fun _ => c0 ^ n * (M / s ^ slowCount l)) (words l h) := by
    intro n
    induction n with
    | zero =>
      intro l hl
      rw [JetBound.zero_order_iff]
      rintro ⟨a, y⟩ ⟨ha, -⟩
      have ha' : a = x := ha
      rw [ha', pow_zero, one_mul]
      exact hw l (by omega) y
    | succ n ih =>
      intro l hl
      have hnn : 0 ≤ M / s ^ slowCount l := div_nonneg hM (pow_nonneg hs.le _)
      have h0 : JetBound (slowScale d (Point d) s) 0 ({x} ×ˢ univ) (fun _ => c0 ^ n * (M / s ^ slowCount l))
          (words l h) := by
        rw [JetBound.zero_order_iff]
        rintro ⟨a, y⟩ ⟨ha, -⟩
        have ha' : a = x := ha
        rw [ha']
        exact (hw l (by omega) y).trans (le_mul_of_one_le_left hnn (one_le_pow₀ hc1))
      have h1 : ∀ a, JetBound (slowScale d (Point d) s) n ({x} ×ˢ univ) (fun _ => c0 ^ n * (M / s ^ slowCount l))
          (fun z => fderiv ℝ (words l h) z (slowScale d (Point d) s (pairBasis d a))) := by
        intro a
        have hih := ih (a :: l) (by simp only [List.length_cons]; omega)
        rw [pairBasis_apply]
        cases a with
        | inl a =>
          have he : slowScale d (Point d) s (dir (Sum.inl a)) = s • dir (Sum.inl a) := by
            simp [dir, slowScale]
          have hfun : (fun z => fderiv ℝ (words l h) z (slowScale d (Point d) s (dir (Sum.inl a)))) =
              fun z => s • words (Sum.inl a :: l) h z := by
            funext z
            rw [he, map_smul]
            rfl
          rw [hfun]
          refine (hih.const_smul (hsm _) s).mono fun _ _ => le_of_eq ?_
          rw [abs_of_pos hs, slowCount_inl, pow_succ]
          field_simp
        | inr b =>
          have he : slowScale d (Point d) s (dir (Sum.inr b)) = dir (Sum.inr b) := by
            simp [dir, slowScale]
          rw [slowCount_inr] at hih
          rw [he]
          exact hih
      refine (JetBound.succ_of_fderiv (pairBasis d) h0 h1 (hsm l)).mono fun _ _ => le_of_eq ?_
      rw [← hc0, pow_succ]
      ring
  have := key r [] (by simp)
  simpa [slowCount, words] using this

end BoundaryLayers.Stages
