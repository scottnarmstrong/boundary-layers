/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Coordinates
public import BoundaryLayers.Proofs.Regularity.SlowColumns.FastBlock
public import BoundaryLayers.Proofs.Regularity.SlowColumns.PoleRows
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Resolvent

/-! Complementary coordinates in the slow-pair lemma. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers.SlowColumns

open ContinuousLinearMap

variable {σ V F U : Type} [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

abbrev Complement (V F : Type) (j : σ) :=
  ({k // k ≠ j} → V) × (F × F) × ({k // k ≠ j} → V)

variable (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (j : σ)

def readComplement : U × U →L[ℂ] Complement V F j :=
  ContinuousLinearMap.prod ((slowRead slow j).comp (fst ℂ U U))
    (ContinuousLinearMap.prod
      (ContinuousLinearMap.prod ((ContinuousLinearMap.adjoint fast).comp (fst ℂ U U))
          ((ContinuousLinearMap.adjoint fast).comp (snd ℂ U U)))
      ((slowRead slow j).comp (snd ℂ U U)))

def writeComplement : Complement V F j →L[ℂ] U × U :=
  (((slowWrite slow j).comp (fst ℂ _ _)) +
    fast.comp ((fst ℂ F F).comp ((fst ℂ _ _).comp (snd ℂ _ _)))).prod
  ((slowWrite slow j).comp ((snd ℂ _ _).comp (snd ℂ _ _)) +
    fast.comp ((snd ℂ F F).comp ((fst ℂ _ _).comp (snd ℂ _ _))))

theorem read_write (h : PoleSplit slow fast) (x : Complement V F j) :
    readComplement slow fast j (writeComplement slow fast j x) = x := by
  rcases x with ⟨u, ⟨f, g⟩, v⟩
  change (slowRead slow j (slowWrite slow j u + fast f),
    ((ContinuousLinearMap.adjoint fast (slowWrite slow j u + fast f),
        ContinuousLinearMap.adjoint fast (slowWrite slow j v + fast g)),
      slowRead slow j (slowWrite slow j v + fast g))) = _
  simp only [map_add, slowRead_slowWrite h, slowRead_fast h, fastRead_slowWrite h,
    adjoint_isometry fast h.fast_norm, zero_add, add_zero]

theorem write_read (h : PoleSplit slow fast) (z : U × U) :
    writeComplement slow fast j (readComplement slow fast j z) =
      (z.1 - slow j (ContinuousLinearMap.adjoint (slow j) z.1),
          z.2 - slow j (ContinuousLinearMap.adjoint (slow j) z.2)) :=
  Prod.ext (slowWrite_slowRead_add h j z.1) (slowWrite_slowRead_add h j z.2)

theorem norm_readComplement (h : PoleSplit slow fast) : ‖readComplement slow fast j‖ ≤ 1 := by
  have hf : ‖fast‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by rw [h.fast_norm, one_mul]
  have ha : ‖ContinuousLinearMap.adjoint fast‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have hfast (u : U) : ‖ContinuousLinearMap.adjoint fast u‖ ≤ ‖u‖ :=
    ((ContinuousLinearMap.adjoint fast).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  have hslow (u : U) : ‖slowRead slow j u‖ ≤ ‖u‖ :=
    ((slowRead slow j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_slowRead_le h j))
  apply opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  change max ‖slowRead slow j z.1‖
    (max (max ‖ContinuousLinearMap.adjoint fast z.1‖ ‖ContinuousLinearMap.adjoint fast z.2‖) ‖slowRead slow j z.2‖)
        ≤ ‖z‖
  exact max_le ((hslow _).trans (_root_.norm_fst_le _))
    (max_le (max_le ((hfast _).trans (_root_.norm_fst_le _)) ((hfast _).trans (_root_.norm_snd_le _)))
      ((hslow _).trans (_root_.norm_snd_le _)))

theorem norm_writeComplement (h : PoleSplit slow fast) :
    ‖writeComplement slow fast j‖ ≤ (Fintype.card σ : ℝ) + 1 := by
  have hcard : (0 : ℝ) ≤ Fintype.card σ := by positivity
  apply opNorm_le_bound _ (by positivity)
  intro x
  change max ‖slowWrite slow j x.1 + fast x.2.1.1‖
    ‖slowWrite slow j x.2.2 + fast x.2.1.2‖ ≤ _
  have hb {v : {k // k ≠ j} → V} {f : F} (hv : ‖v‖ ≤ ‖x‖) (hf : ‖f‖ ≤ ‖x‖) :
      ‖slowWrite slow j v + fast f‖ ≤ ((Fintype.card σ : ℝ) + 1) * ‖x‖ := calc
    _ ≤ ‖slowWrite slow j v‖ + ‖fast f‖ := norm_add_le _ _
    _ ≤ (Fintype.card σ : ℝ) * ‖v‖ + ‖f‖ := by
      rw [h.fast_norm]
      exact add_le_add (((slowWrite slow j).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_slowWrite_le h j) (norm_nonneg _))) le_rfl
    _ ≤ _ := by rw [add_mul, one_mul]; gcongr
  exact max_le
    (hb (_root_.norm_fst_le _) ((_root_.norm_fst_le _).trans ((_root_.norm_fst_le _).trans (_root_.norm_snd_le _))))
    (hb ((_root_.norm_snd_le _).trans (_root_.norm_snd_le _))
      ((_root_.norm_snd_le _).trans ((_root_.norm_fst_le _).trans (_root_.norm_snd_le _))))

section Generator

variable {W G : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  (o : LayerOps U W G)

def complementaryGenerator : Complement V F j →L[ℂ] Complement V F j :=
  (readComplement slow fast j).comp (o.generator.comp (writeComplement slow fast j))

theorem complementaryGenerator_slowPotential
    (h : PoleSplit slow fast) (a : σ → ℝ) (ht : ∀ k v, o.tangent (slow k v) = 0)
    (hp : ∀ k v, o.phase (slow k v) = (Complex.I * (a k : ℂ)) • slow k v)
    (u : {k // k ≠ j} → V) :
    complementaryGenerator slow fast j o (u, 0, 0) =
      (fun k => (Complex.I * (a k.1 : ℂ)) • u k, 0, 0) := by
  let v : {k // k ≠ j} → V := fun k => (Complex.I * (a k.1 : ℂ)) • u k
  have ht' : o.tangent (slowWrite slow j u) = 0 := by
    simp [slowWrite, sum_apply, map_sum, ht]
  have hp' : o.phase (slowWrite slow j u) = slowWrite slow j v := by
    simp [slowWrite, sum_apply, map_sum, hp, v]
  have hwrite : writeComplement slow fast j (u, 0, 0) = (slowWrite slow j u, 0) := by
    change (slowWrite slow j u + fast 0, slowWrite slow j 0 + fast 0) = _
    simp
  have hsl : o.slope (slowWrite slow j u, 0) = 0 := by
    change ContinuousLinearMap.inverse o.block
      (ContinuousLinearMap.adjoint o.normal (o.coeff (o.tangent (slowWrite slow j u))) -
        o.embed 0) = 0
    simp [ht']
  have hflux : o.flux (slowWrite slow j u, 0) = 0 := by
    change o.coeff (o.tangent (slowWrite slow j u) - o.normal (o.slope (slowWrite slow j u, 0))) = 0
    simp [ht', hsl]
  have hgen : o.generator (slowWrite slow j u, 0) = (slowWrite slow j v, 0) := by
    change (o.phase (slowWrite slow j u) + ContinuousLinearMap.adjoint o.embed
      (o.slope (slowWrite slow j u, 0)), o.phase 0 -
      ContinuousLinearMap.adjoint o.tangent (o.flux (slowWrite slow j u, 0))) = _
    simp [hsl, hflux, hp']
  change readComplement slow fast j (o.generator (writeComplement slow fast j (u, 0, 0))) = _
  rw [hwrite, hgen, ← show writeComplement slow fast j (v, 0, 0) = (slowWrite slow j v, 0) by
    change (slowWrite slow j v + fast 0, slowWrite slow j 0 + fast 0) = _
    simp]
  exact read_write slow fast j h _

theorem complementaryGenerator_slowFlux
    {K : ℝ} (h : o.IsLayer K) (split : PoleSplit slow fast)
    (a : σ → ℝ) (ht : ∀ k v, o.tangent (slow k v) = 0)
    (hp : ∀ k v, o.phase (slow k v) = (Complex.I * (a k : ℂ)) • slow k v)
    (x : Complement V F j) :
    (complementaryGenerator slow fast j o x).2.2 =
      fun k => (Complex.I * (a k.1 : ℂ)) • x.2.2 k := by
  funext k
  let z := writeComplement slow fast j x
  change ContinuousLinearMap.adjoint (slow k.1) (o.generator z).2 = _
  have hrow := generator_slow_flux o h (slow k.1) 0 (a k.1) (0 : V →L[ℂ] G)
    (hp k.1) (by simpa using ht k.1) z
  rw [hrow]
  simp only [Complex.ofReal_zero, zero_smul, sub_zero]
  have hread := congrArg (fun w : Complement V F j => w.2.2 k) (read_write slow fast j split x)
  exact congrArg ((Complex.I * (a k.1 : ℂ)) • ·) hread

theorem complementaryGenerator_fast
    (w : F × F) :
    (complementaryGenerator slow fast j o (0, w, 0)).2.1 = (fastLayer o fast).generator w := by
  rw [fastLayer_generator]
  have hwrite : writeComplement slow fast j (0, w, 0) = (fast w.1, fast w.2) := by
    change (slowWrite slow j 0 + fast w.1, slowWrite slow j 0 + fast w.2) = _
    simp
  change ((ContinuousLinearMap.adjoint fast) (o.generator (writeComplement slow fast j (0, w, 0))).1,
    (ContinuousLinearMap.adjoint fast) (o.generator (writeComplement slow fast j (0, w, 0))).2) = _
  rw [hwrite]

theorem complementaryResolvent {K B : ℝ}
    (hK : 2 ≤ K) (hB : 2 ≤ B) (h : o.IsLayer K) (split : PoleSplit slow fast)
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ F]
    (a : σ → ℝ) (ht : ∀ k v, o.tangent (slow k v) = 0)
    (hp : ∀ k v, o.phase (slow k v) = (Complex.I * (a k : ℂ)) • slow k v)
    (hsep : ∀ k ≠ j, K⁻¹ ≤ |a k - a j|)
    (hKB : K ≤ B) (hN : ‖complementaryGenerator slow fast j o‖ + |a j| ≤ B)
    (c : ℕ) (hdiss : GraphDissipative (K ^ c)⁻¹ (K ^ c) (fastLayer o fast).generator)
    (hfast : 2 * K ^ c ≤ B) :
    let T := complementaryGenerator slow fast j o -
      (Complex.I * (a j : ℂ)) • ContinuousLinearMap.id ℂ (Complement V F j)
    ∃ N : Complement V F j →L[ℂ] Complement V F j,
      (∀ x, N (T x) = x ∧ T (N x) = x) ∧ ‖N‖ ≤ B ^ 8 := by
  let X := {k // k ≠ j} → V
  let Y := F × F
  let μ : ℂ := Complex.I * (a j : ℂ)
  let A : X →L[ℂ] X := pi fun k => (Complex.I * (a k.1 : ℂ) - μ) • proj k
  let D : Y →L[ℂ] Y := (fastLayer o fast).generator - μ • ContinuousLinearMap.id ℂ Y
  let T := complementaryGenerator slow fast j o - μ • ContinuousLinearMap.id ℂ (Complement V F j)
  change ∃ N : Complement V F j →L[ℂ] Complement V F j,
    (∀ x, N (T x) = x ∧ T (N x) = x) ∧ ‖N‖ ≤ B ^ 8
  have hTnorm : ‖T‖ ≤ B := by
    have hμ : ‖μ‖ = |a j| := by simp [μ, Complex.norm_real, Real.norm_eq_abs]
    unfold T
    refine (norm_sub_le (complementaryGenerator slow fast j o)
      (μ • ContinuousLinearMap.id ℂ (Complement V F j))).trans ?_
    apply (add_le_add le_rfl ?_).trans hN
    have hid : ‖ContinuousLinearMap.id ℂ (Complement V F j)‖ ≤ 1 := norm_id_le
    calc
      _ ≤ ‖μ‖ * ‖ContinuousLinearMap.id ℂ (Complement V F j)‖ := opNorm_smul_le _ _
      _ ≤ _ := by rw [hμ]; exact mul_le_of_le_one_right (abs_nonneg _) hid
  let i₂ : Y →L[ℂ] X × Y × X := (inr ℂ X (Y × X)).comp (inl ℂ Y X)
  let i₃ : X →L[ℂ] X × Y × X := (inr ℂ X (Y × X)).comp (inr ℂ Y X)
  let B₁ := (fst ℂ X (Y × X)).comp (T.comp i₂)
  let C₁ := (fst ℂ X (Y × X)).comp (T.comp i₃)
  let F₁ := (fst ℂ Y X).comp ((snd ℂ X (Y × X)).comp (T.comp i₃))
  have hfirst (x : X) : T (x, 0, 0) = (A x, 0, 0) := by
    change complementaryGenerator slow fast j o (x, 0, 0) - μ • (x, 0, 0) = _
    rw [complementaryGenerator_slowPotential slow fast j o split a ht hp]
    apply Prod.ext
    · funext k
      exact (sub_smul (Complex.I * (a k.1 : ℂ)) μ (x k)).symm
    · simp; rfl
  have hlast (x : X × Y × X) : (T x).2.2 = A x.2.2 := by
    change (complementaryGenerator slow fast j o x - μ • x).2.2 = _
    rw [Prod.snd_sub, Prod.snd_sub, complementaryGenerator_slowFlux slow fast j o h split a ht hp]
    funext k
    exact (sub_smul (Complex.I * (a k.1 : ℂ)) μ (x.2.2 k)).symm
  have hmid (y : Y) : (T (0, y, 0)).2.1 = D y := by
    change (complementaryGenerator slow fast j o (0, y, 0) - μ • (0, y, 0)).2.1 = _
    rw [Prod.snd_sub, Prod.fst_sub, complementaryGenerator_fast]
    rfl
  have hrows (x : X) (y : Y) (z : X) :
      T (x, y, z) = (A x + B₁ y + C₁ z, D y + F₁ z, A z) := by
    rw [show (x, y, z) = (x, 0, 0) + (0, y, 0) + (0, 0, z) by simp,
      map_add, map_add, hfirst]
    have h₂ : T (0, y, 0) = (B₁ y, D y, 0) :=
      Prod.ext rfl (Prod.ext (hmid y) ((hlast _).trans (map_zero A)))
    have h₃ : T (0, 0, z) = (C₁ z, F₁ z, A z) :=
      Prod.ext rfl (Prod.ext rfl (hlast _))
    rw [h₂, h₃]
    simp
  have hA (x : X) : ‖x‖ ≤ B * ‖A x‖ := by
    apply (diagonal_lower (K := K) (by linarith) (fun k : {k // k ≠ j} =>
      Complex.I * (a k.1 : ℂ) - μ) ?_ x).trans
    · change K * ‖A x‖ ≤ _
      exact mul_le_mul_of_nonneg_right hKB (norm_nonneg _)
    · intro k
      have he : Complex.I * (a k.1 : ℂ) - μ = Complex.I * (((a k.1 - a j : ℝ) : ℂ)) := by
        rw [Complex.ofReal_sub, mul_sub]
      rw [he, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hsep k.1 k.property
  obtain ⟨N, hNinv, hNbound⟩ := imaginaryResolvent (pow_pos (by linarith) c) hdiss (a j)
  have hD (y : Y) : ‖y‖ ≤ B * ‖D y‖ := calc
    _ = ‖N (D y)‖ := congrArg norm (hNinv y).1.symm
    _ ≤ ‖N‖ * ‖D y‖ := N.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right (hNbound.trans hfast) (norm_nonneg _)
  have hrest (v : X × Y × X) : ‖T v‖ ≤ B * ‖v‖ :=
    (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _))
  have hB₁ : ‖B₁‖ ≤ B := by
    apply opNorm_le_bound _ (by linarith)
    intro y
    change ‖(T (0, y, 0)).1‖ ≤ _
    exact (_root_.norm_fst_le _).trans (by simpa using hrest (0, y, 0))
  have hC₁ : ‖C₁‖ ≤ B := by
    apply opNorm_le_bound _ (by linarith)
    intro x
    change ‖(T (0, 0, x)).1‖ ≤ _
    exact (_root_.norm_fst_le _).trans (by simpa using hrest (0, 0, x))
  have hF₁ : ‖F₁‖ ≤ B := by
    apply opNorm_le_bound _ (by linarith)
    intro x
    change ‖(T (0, 0, x)).2.1‖ ≤ _
    exact (_root_.norm_fst_le _).trans ((_root_.norm_snd_le _).trans (by simpa using hrest (0, 0, x)))
  exact triangularInverse hB T A D A B₁ C₁ F₁ hrows hA hD hA hB₁ hC₁ hF₁

end Generator

end BoundaryLayers.SlowColumns
