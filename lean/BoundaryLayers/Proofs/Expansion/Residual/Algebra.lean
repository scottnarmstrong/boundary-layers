/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Residual.TermBounds

/-! The flux of a function in units of `ε`, linearity of the action of the coefficients, and closure properties of
layer fields. Expansion paper, proof of Lemma 8.2. -/

open Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Residual

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

/-! ## Linearity of the action of the coefficients -/

public theorem act_add (M : Tensor d m) (G H : Fin d → Value m) (i : Fin d) :
    act M (fun j => G j + H j) i = act M G i + act M H i := by
  ext γ
  simp [act, vec, mul_add, Finset.sum_add_distrib]

public theorem act_sub (M : Tensor d m) (G H : Fin d → Value m) (i : Fin d) :
    act M (fun j => G j - H j) i = act M G i - act M H i := by
  ext γ
  simp [act, vec, mul_sub, Finset.sum_sub_distrib]

public theorem act_smul (M : Tensor d m) (c : ℝ) (G : Fin d → Value m) (i : Fin d) :
    act M (fun j => c • G j) i = c • act M G i := by
  ext γ
  simp [act, vec, Finset.mul_sum, mul_left_comm]

public theorem act_zero (M : Tensor d m) (i : Fin d) : act M (fun _ => (0 : Value m)) i = 0 := by
  ext γ
  simp [act, vec]

public theorem act_sum {ι : Type*} (s : Finset ι) (M : Tensor d m) (G : ι → Fin d → Value m) (i : Fin d) :
    act M (fun j => ∑ k ∈ s, G k j) i = ∑ k ∈ s, act M (G k) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using act_zero M i
  | insert b s hb ih => simp only [Finset.sum_insert hb, act_add, ih]

/-! ## The flux and its divergence, in units of `ε` -/

/-- `A(x/ε) ε∇u`, component `i`. -/
@[expose] public def flx (A : Coeff d m) (ε : ℝ) (u : Field d m) (i : Fin d) : Field d m :=
  fun y => act (A (ε⁻¹ • y)) (fun k => ε • derivCoord k u y) i

/-- `ε div F`. -/
@[expose] public def dv (ε : ℝ) (F : Fin d → Field d m) : Field d m := fun y => ∑ i, ε • derivCoord i (F i) y

public theorem contDiffOn_derivCoord {O : Set (Point d)} (hO : IsOpen O) {u : Field d m}
    (hu : ContDiffOn ℝ ∞ u O) (k : Fin d) : ContDiffOn ℝ ∞ (fun y => derivCoord k u y) O :=
  (hu.fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply contDiffOn_const

public theorem contDiffOn_flx {A : Coeff d m} (hA : SmoothCoefficients A) (ε : ℝ) {O : Set (Point d)}
    (hO : IsOpen O) {u : Field d m} (hu : ContDiffOn ℝ ∞ u O) (i : Fin d) : ContDiffOn ℝ ∞ (flx A ε u i) O := by
  have h : SmoothNear O (flx A ε u i) := by
    refine Stages.smoothNear_act (A := fun y => A (ε⁻¹ • y)) (G := fun k y => ε • derivCoord k u y)
      (fun i j α β => Stages.smoothNear_of_contDiff ((hA.2 i j α β).comp (contDiff_const_smul _)))
      (fun k => ⟨O, hO, subset_rfl, (contDiffOn_derivCoord hO hu k).const_smul ε⟩) i
  obtain ⟨U, _, hOU, h1⟩ := h
  exact h1.mono hOU

public theorem differentiableAt_of_contDiffOn {O : Set (Point d)} (hO : IsOpen O) {u : Field d m}
    (hu : ContDiffOn ℝ ∞ u O) {y : Point d} (hy : y ∈ O) : DifferentiableAt ℝ u y :=
  (hu.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)

/-- The divergence of the flux of a sum of smooth functions. -/
public theorem dv_flx_sum {ι : Type*} {A : Coeff d m} (hA : SmoothCoefficients A) (ε : ℝ) {O : Set (Point d)}
    (hO : IsOpen O) (I : Finset ι) {w u : Field d m} {v : ι → Field d m} (hu : ContDiffOn ℝ ∞ u O)
    (hv : ∀ α ∈ I, ContDiffOn ℝ ∞ (v α) O) (hw : EqOn w (fun y => u y + ∑ α ∈ I, v α y) O) {y : Point d}
    (hy : y ∈ O) : dv ε (flx A ε w) y = dv ε (flx A ε u) y + ∑ α ∈ I, dv ε (flx A ε (v α)) y := by
  have h1 : ∀ i, EqOn (flx A ε w i) (fun z => flx A ε u i z + ∑ α ∈ I, flx A ε (v α) i z) O := by
    intro i z hz
    have e : ∀ k, derivCoord k w z = derivCoord k u z + ∑ α ∈ I, derivCoord k (v α) z := by
      intro k
      have h2 : w =ᶠ[𝓝 z] fun y => u y + ∑ α ∈ I, v α y := hw.eventuallyEq_of_mem (hO.mem_nhds hz)
      unfold derivCoord
      rw [h2.fderiv_eq, fderiv_fun_add (differentiableAt_of_contDiffOn hO hu hz)
        (DifferentiableAt.fun_sum fun α hα => differentiableAt_of_contDiffOn hO (hv α hα) hz),
        fderiv_fun_sum fun α hα => differentiableAt_of_contDiffOn hO (hv α hα) hz]
      simp
    simp only [flx, e, smul_add, Finset.smul_sum]
    rw [act_add, act_sum]
  have h3 : ∀ i, derivCoord i (flx A ε w i) y =
      derivCoord i (flx A ε u i) y + ∑ α ∈ I, derivCoord i (flx A ε (v α) i) y := by
    intro i
    have h2 := (h1 i).eventuallyEq_of_mem (hO.mem_nhds hy)
    have hdu := differentiableAt_of_contDiffOn hO (contDiffOn_flx hA ε hO hu i) hy
    have hdv : ∀ α ∈ I, DifferentiableAt ℝ (flx A ε (v α) i) y := fun α hα =>
      differentiableAt_of_contDiffOn hO (contDiffOn_flx hA ε hO (hv α hα) i) hy
    unfold derivCoord
    rw [h2.fderiv_eq, fderiv_fun_add hdu (DifferentiableAt.fun_sum hdv), fderiv_fun_sum hdv]
    simp
  simp only [dv, h3, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- The equation in terms of the flux in units of `ε`. -/
public theorem residual_eq {A : Coeff d m} (hA : SmoothCoefficients A) {ε : ℝ} (hε : ε ≠ 0) {O : Set (Point d)}
    (hO : IsOpen O) {w : Field d m} (hw : ContDiffOn ℝ ∞ w O) (F : Field d m) {y : Point d} (hy : y ∈ O) :
    ε ^ 2 • (F y - ellipticOp (oscillating A ε) w y) = ε ^ 2 • F y + dv ε (flx A ε w) y := by
  have e : ∀ i, EqOn (flx A ε w i) (fun z => ε • BoundaryLayers.flux (oscillating A ε) w i z) O := by
    intro i z _
    simp only [flx]
    rw [act_smul]
    rfl
  have h1 : ∀ i, ε • derivCoord i (flx A ε w i) y =
      ε ^ 2 • derivCoord i (BoundaryLayers.flux (oscillating A ε) w i) y := by
    intro i
    have h2 := (e i).eventuallyEq_of_mem (hO.mem_nhds hy)
    have hd : DifferentiableAt ℝ (BoundaryLayers.flux (oscillating A ε) w i) y := by
      have h3 := differentiableAt_of_contDiffOn hO (contDiffOn_flx hA ε hO hw i) hy
      have h4 : BoundaryLayers.flux (oscillating A ε) w i =ᶠ[𝓝 y] fun z => ε⁻¹ • flx A ε w i z := by
        filter_upwards [hO.mem_nhds hy] with z hz
        rw [e i hz, smul_smul, inv_mul_cancel₀ hε, one_smul]
      exact (h3.fun_const_smul ε⁻¹).congr_of_eventuallyEq h4
    unfold derivCoord
    rw [h2.fderiv_eq, fderiv_fun_const_smul hd, sq, mul_smul]
    rfl
  simp only [dv, ellipticOp, h1, sub_neg_eq_add, smul_add, Finset.smul_sum]

/-! ## Layer fields -/

public theorem layer_sum {ι : Type*} {S : Set (Point d)} (s : Finset ι) {F : ι → LayerField d m}
    (h : ∀ k ∈ s, IsLayerField col S (F k)) : IsLayerField col S fun z => ∑ k ∈ s, F k z := by
  refine ⟨SmoothNear.finset_sum s fun k hk => (h k hk).smooth, ?_, ?_, ?_⟩
  · intro p hp t ht y z
    exact Finset.sum_congr rfl fun k hk => (h k hk).periodic p hp t ht y z
  · intro z hz
    exact Finset.sum_congr rfl fun k hk => (h k hk).foot z hz
  · intro z hz hn
    exact Finset.sum_eq_zero fun k hk => (h k hk).support z hz hn

public theorem layer_add {S : Set (Point d)} {F G : LayerField d m} (hF : IsLayerField col S F)
    (hG : IsLayerField col S G) : IsLayerField col S fun z => F z + G z := by
  refine ⟨Stages.smoothNear_add hF.smooth hG.smooth, ?_, ?_, ?_⟩
  · intro p hp t ht y z
    exact congrArg₂ (· + ·) (hF.periodic p hp t ht y z) (hG.periodic p hp t ht y z)
  · intro z hz
    exact congrArg₂ (· + ·) (hF.foot z hz) (hG.foot z hz)
  · intro z hz hn
    rw [hF.support z hz hn, hG.support z hz hn, add_zero]

public theorem layer_act {S : Set (Point d)} {A : Coeff d m} (hA : SmoothCoefficients A)
    {G : Fin d → LayerField d m} (h : ∀ k, IsLayerField col S (G k)) (i : Fin d) :
    IsLayerField col S fun z => act (A z.2.1) (fun k => G k z) i := by
  refine ⟨Stages.smoothNear_act (A := fun z : Point d × Point d × ℝ => A z.2.1) (G := G)
    (fun i j α β => Stages.smoothNear_of_contDiff ((hA.2 i j α β).comp (contDiff_fst.comp contDiff_snd)))
    (fun k => (h k).smooth) i, ?_, ?_, ?_⟩
  · intro p hp t ht y c
    have e : (fun k => G k (p, y + lattice c, t)) = fun k => G k (p, y, t) :=
      funext fun k => (h k).periodic p hp t ht y c
    change act (A (y + lattice c)) (fun k => G k (p, y + lattice c, t)) i = act (A y) (fun k => G k (p, y, t)) i
    rw [e, hA.1 y c]
  · intro z hz
    have e : (fun k => G k z) = fun k => G k (col.foot z.1, z.2) := funext fun k => (h k).foot z hz
    change act (A z.2.1) (fun k => G k z) i = act (A z.2.1) (fun k => G k (col.foot z.1, z.2)) i
    rw [e]
  · intro z hz hn
    have e : (fun k => G k z) = fun _ => 0 := funext fun k => (h k).support z hz hn
    change act (A z.2.1) (fun k => G k z) i = 0
    rw [e, act_zero]

/-- A free tail does not contribute to `D`. -/
public theorem frozenD_eq_of_step {A : Coeff d m} {ε : ℝ} {ν : Point d} {h : Point d × Point d → Value m}
    {Z' : LayerField d m} {Q' : Fin d → LayerField d m} {W Z : LayerField d m} {Q : Fin d → LayerField d m}
    {b : Point d × Point d → Value m} (hs : LayerStep col A ε ν h Z' Q' W Z Q b) {S : Set (Point d)}
    (hZ : SmoothNear (layerSet col) Z) (hb : IsTraceField col S b)
    (hfree : ∀ p ∈ col.region, IsFree ν fun y => b (p, y)) (hν : ‖ν‖ = 1) {z : Point d × Point d × ℝ}
    (hz : z ∈ layerSet col) (k : Fin d) : frozenD ν k W z = frozenD ν k Z z := by
  set Λ : Point d × Point d × ℝ →L[ℝ] Point d × Point d :=
    (ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ (Point d) ℝ).comp (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ)) +
        ((ContinuousLinearMap.snd ℝ (Point d) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ))).smulRight ν) with hΛ
  have hW : W = fun w => Z w + b (Λ w) := by
    funext w
    have := hs.remainder w.1 w.2.1 w.2.2
    change W w = Z w + b (w.1, w.2.1 + w.2.2 • ν)
    rw [this, sub_add_cancel]
  have hbd : DifferentiableAt ℝ b (Λ z) :=
    (Stages.smoothNear_contDiffAt hb.smooth (z := Λ z) ⟨hz.1, mem_univ _⟩).differentiableAt (by simp)
  have hZd : DifferentiableAt ℝ Z z := (Stages.smoothNear_contDiffAt hZ hz).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun w => b (Λ w)) ((fderiv ℝ b (Λ z)).comp Λ) z :=
    hbd.hasFDerivAt.comp z Λ.hasFDerivAt
  have h0 : fderiv ℝ b (Λ z) (Λ (0, basis k, -ν k)) = 0 := by
    set v : Point d := basis k + (-ν k) • ν with hv
    have e : Λ (0, basis k, -ν k) = (0, v) := rfl
    have hperp : inner ℝ ν v = 0 := by
      rw [hv, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν]
      simp [BoundaryLayers.basis, EuclideanSpace.inner_single_right]
    have hline : HasDerivAt (fun s : ℝ => Λ z + s • ((0 : Point d), v)) ((0 : Point d), v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : Point d), v)).const_add (Λ z)
    have hbd' : HasFDerivAt b (fderiv ℝ b (Λ z)) (Λ z + (0 : ℝ) • ((0 : Point d), v)) := by
      simpa using hbd.hasFDerivAt
    have h2 := hbd'.comp_hasDerivAt (0 : ℝ) hline
    have h3 : (b ∘ fun s : ℝ => Λ z + s • ((0 : Point d), v)) = fun _ => b (Λ z) := by
      funext s
      have := hfree z.1 hz.1 (Λ z).2 (s • v) (by rw [inner_smul_right, hperp, mul_zero])
      change b ((Λ z).1 + s • 0, (Λ z).2 + s • v) = b (Λ z)
      rw [smul_zero, add_zero]
      exact this
    rw [h3] at h2
    rw [e]
    exact h2.unique (hasDerivAt_const _ _)
  have h4 := (hZd.hasFDerivAt.add h1).fderiv
  unfold frozenD
  rw [hW]
  change fderiv ℝ (Z + fun w => b (Λ w)) z (0, basis k, -ν k) = fderiv ℝ Z z (0, basis k, -ν k)
  rw [h4, add_apply, ContinuousLinearMap.comp_apply, h0, add_zero]

end BoundaryLayers.Residual
