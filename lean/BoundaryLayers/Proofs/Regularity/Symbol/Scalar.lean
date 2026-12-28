/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
import all BoundaryLayers.Proofs.Regularity.Symbol.Main
import BoundaryLayers.Proofs.Regularity.Layer.Energy
import BoundaryLayers.Proofs.Regularity.BallLimit.Arrays

/-! The Dirichlet-to-Neumann number of a scalar symmetric constant coefficient:
`√((n·Hn)(ξ·Hξ) - (n·Hξ)²)`. -/

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

/-- The bilinear form `v·Hw` of a scalar tensor. -/
public def scalarForm (H : Tensor d 1) (v w : Point d) : ℝ := ∑ i, ∑ j, v i * H i j 0 0 * w j

private theorem contract_tensor (H : Tensor d 1) (v w : Point d) (u : PhaseVec (Fin 1)) :
    ContinuousLinearMap.adjoint (normalMap v) (tensorMap H (normalMap w u)) =
      (scalarForm H v w : ℂ) • u := by
  rw [BallLimit.adjoint_normalMap]
  ext α
  obtain rfl : α = 0 := Subsingleton.elim _ _
  change (∑ i, (v i : ℂ) * ∑ j, ∑ β : Fin 1, (H i j 0 β : ℂ) * ((w j : ℂ) * u β)) =
    (scalarForm H v w : ℂ) * u 0
  simp only [scalarForm, Fin.sum_univ_one, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem scalarForm_comm (H : Tensor d 1) (hs : ∀ i j, H i j = H j i) (v w : Point d) :
    scalarForm H v w = scalarForm H w v := by
  unfold scalarForm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hs j i]
    ring

private theorem form_lower {ell : ℝ} {H : Tensor d 1} (he : Elliptic ell (fun _ => H)) (v : Point d) :
    ell * ‖v‖ ^ 2 ≤ scalarForm H v v := by
  have h := (he.2 0 (fun i _ => v i)).1
  simpa only [gradientNormSq, energyForm, Fin.sum_univ_one, scalarForm,
    EuclideanSpace.real_norm_sq_eq] using h

private theorem tensor_accretive {ell : ℝ} {H : Tensor d 1} (he : Elliptic ell (fun _ => H)) :
    PhaseAccretive ell ‖tensorMap H‖ (tensorMap H) := by
  refine ⟨le_rfl, fun ζ => ?_⟩
  let x : Point d := WithLp.toLp 2 fun i => (ζ (i, 0)).re
  let y : Point d := WithLp.toLp 2 fun i => (ζ (i, 0)).im
  have hnorm : ‖ζ‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [x, y, sq]
  have hform : (inner ℂ ζ (tensorMap H ζ)).re = scalarForm H x x + scalarForm H y y := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Complex.re_sum]
    unfold scalarForm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_one]
    change (inner ℂ (ζ (i, 0)) (∑ j, ∑ β : Fin 1, (H i j 0 β : ℂ) * ζ (j, β))).re = _
    simp only [Fin.sum_univ_one, inner_sum, Complex.re_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, x, y]
    ring
  rw [hnorm, hform, mul_add]
  exact add_le_add (form_lower he x) (form_lower he y)

/-- The number under the square root is positive. -/
public theorem scalarSymbol_pos {ell : ℝ} {H : Tensor d 1} (he : Elliptic ell (fun _ => H))
    (hs : ∀ i j, H i j = H j i) (n ξ : Point d) (hn : ‖n‖ = 1) (hξ : ‖ξ‖ = 1) (h : inner ℝ n ξ = 0) :
    0 < scalarForm H n n * scalarForm H ξ ξ - scalarForm H n ξ ^ 2 := by
  have ha : 0 < scalarForm H n n := by
    have := form_lower he n
    rw [hn, one_pow, mul_one] at this
    exact he.1.trans_le this
  set t := scalarForm H n ξ / scalarForm H n n with ht
  have hexp : scalarForm H (ξ - t • n) (ξ - t • n) =
      scalarForm H ξ ξ - t * scalarForm H n ξ - t * scalarForm H ξ n + t ^ 2 * scalarForm H n n := by
    unfold scalarForm
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hne : ξ - t • n ≠ 0 := by
    intro h0
    have h1 := congrArg (fun w => inner ℝ ξ w) h0
    simp only [inner_sub_right, inner_smul_right, inner_zero_right, real_inner_comm n ξ, h, mul_zero,
      sub_zero, real_inner_self_eq_norm_sq, hξ, one_pow] at h1
    exact one_ne_zero h1
  have hpos : 0 < scalarForm H (ξ - t • n) (ξ - t • n) :=
    (mul_pos he.1 (pow_pos (norm_pos_iff.mpr hne) 2)).trans_le (form_lower he _)
  rw [hexp, scalarForm_comm H hs ξ n] at hpos
  have hid : scalarForm H n n * scalarForm H ξ ξ - scalarForm H n ξ ^ 2 =
      scalarForm H n n * (scalarForm H ξ ξ - t * scalarForm H n ξ - t * scalarForm H n ξ +
        t ^ 2 * scalarForm H n n) := by
    rw [ht]
    field_simp
    ring
  rw [hid]
  exact mul_pos ha hpos

/-- The Dirichlet-to-Neumann matrix of a scalar symmetric constant coefficient is the multiplication by
`√((n·Hn)(ξ·Hξ) - (n·Hξ)²)`. -/
public theorem symbol_tensorMap_scalar {ell : ℝ} {H : Tensor d 1} (he : Elliptic ell (fun _ => H))
    (hs : ∀ i j, H i j = H j i) (n ξ : Point d) (hn : ‖n‖ = 1) (hξ : ‖ξ‖ = 1) (h : inner ℝ n ξ = 0) :
    symbol (tensorMap H) n ξ =
      (√(scalarForm H n n * scalarForm H ξ ξ - scalarForm H n ξ ^ 2) : ℂ) •
        ContinuousLinearMap.id ℂ (PhaseVec (Fin 1)) := by
  set a := scalarForm H n n with hadef
  set b := scalarForm H n ξ with hbdef
  set c := scalarForm H ξ ξ with hcdef
  set r := √(a * c - b ^ 2) with hrdef
  have hdisc := scalarSymbol_pos he hs n ξ hn hξ h
  rw [← hadef, ← hbdef, ← hcdef] at hdisc
  have hr2 : r ^ 2 = a * c - b ^ 2 := Real.sq_sqrt hdisc.le
  have ha : 0 < a := by
    have := form_lower he n
    rw [hn, one_pow, mul_one] at this
    exact he.1.trans_le this
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hT := tensor_accretive he
  obtain ⟨j, hj, hdis⟩ := RegLayerDissipative.proof
  obtain ⟨e, hgood⟩ := RegSymbolProof.good_graph
  set K : ℝ := 2 + ‖tensorMap H‖ + ell⁻¹ with hKdef
  have hi : 0 < ell⁻¹ := inv_pos.mpr he.1
  have hK : 2 ≤ K := by linarith [norm_nonneg (tensorMap H)]
  have hK0 : 0 < K := by linarith
  obtain ⟨h1, h2⟩ := RegSymbolProof.isLayer (tensorMap H) n ξ he.1 hT hn hξ h hK
    (by linarith) (by linarith [norm_nonneg (tensorMap H)])
  have huniq := (hgood _ (K ^ j) _ (hK.trans (le_self_pow₀ (by linarith) (by omega)))
    (hdis _ _ _ _ K hK h1 h2)).2
  refine (huniq _ (fun u => ?_) (fun u => ?_)).symm
  swap
  · change 0 ≤ (inner ℂ u ((r : ℂ) • u)).re
    rw [inner_smul_right, Complex.re_ofReal_mul]
    have h0 : 0 ≤ (inner ℂ u u).re := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
      exact sq_nonneg _
    exact mul_nonneg (Real.sqrt_nonneg _) h0
  set o := oneMode (tensorMap H) n ξ with ho
  set σ : ℂ := (Complex.I * b - r) / a with hσ
  have htan : o.tangent u = Complex.I • normalMap ξ u := rfl
  have hslope : o.slope (u, (r : ℂ) • u) = σ • u := by
    have hblock : o.block (σ • u) =
        ContinuousLinearMap.adjoint o.normal (o.coeff (o.tangent u)) - o.embed ((r : ℂ) • u) := by
      change ContinuousLinearMap.adjoint (normalMap n) (tensorMap H (normalMap n (σ • u))) =
        ContinuousLinearMap.adjoint (normalMap n) (tensorMap H (Complex.I • normalMap ξ u)) - (r : ℂ) • u
      simp only [map_smul, contract_tensor, ← hadef, ← hbdef, smul_smul, ← sub_smul]
      congr 1
      rw [hσ]
      field_simp
    obtain ⟨eq, heq⟩ := RegLayer.exists_block_equiv h1 hK0
    change ContinuousLinearMap.inverse o.block
      (ContinuousLinearMap.adjoint o.normal (o.coeff (o.tangent u)) - o.embed ((r : ℂ) • u)) = σ • u
    rw [← hblock, ← heq, ContinuousLinearMap.inverse_equiv]
    exact eq.symm_apply_apply _
  have hfirst : (o.generator (u, (r : ℂ) • u)).1 = σ • u := by
    change (0 : PhaseVec (Fin 1)) + ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ _)
      (o.slope (u, (r : ℂ) • u)) = σ • u
    rw [zero_add, ContinuousLinearMap.adjoint_id, hslope]
    rfl
  have hsecond : (o.generator (u, (r : ℂ) • u)).2 =
      -ContinuousLinearMap.adjoint o.tangent
        (tensorMap H (o.tangent u - o.normal (o.slope (u, (r : ℂ) • u)))) := by
    change (0 : PhaseVec (Fin 1)) - _ = _
    rw [zero_sub]
    rfl
  have hadj : ContinuousLinearMap.adjoint o.tangent =
      (-Complex.I) • ContinuousLinearMap.adjoint (normalMap (m := 1) ξ) := by
    change ContinuousLinearMap.adjoint (Complex.I • normalMap ξ) = _
    rw [map_smulₛₗ, Complex.conj_I]
  change (o.generator (u, (r : ℂ) • u)).2 = (r : ℂ) • (o.generator (u, (r : ℂ) • u)).1
  rw [hfirst, hsecond, hslope, htan, hadj]
  change -((-Complex.I) • ContinuousLinearMap.adjoint (normalMap ξ)
    (tensorMap H (Complex.I • normalMap ξ u - normalMap n (σ • u)))) = (r : ℂ) • σ • u
  rw [neg_smul, neg_neg, map_sub (tensorMap H), map_sub (ContinuousLinearMap.adjoint (normalMap ξ)),
    map_smul (tensorMap H), map_smul (ContinuousLinearMap.adjoint (normalMap ξ)), contract_tensor,
    map_smul (normalMap n), map_smul (tensorMap H),
    map_smul (ContinuousLinearMap.adjoint (normalMap ξ)), contract_tensor,
    scalarForm_comm H hs ξ n, ← hbdef, ← hcdef, smul_smul, smul_smul, ← sub_smul, smul_smul, smul_smul]
  congr 1
  have hr2C : (r : ℂ) ^ 2 = a * c - b ^ 2 := by exact_mod_cast hr2
  rw [hσ]
  field_simp
  linear_combination ((c : ℂ) * a - (b : ℂ) ^ 2) * Complex.I_sq + hr2C

/-- The scalar Dirichlet-to-Neumann matrix is even in the frequency. -/
public theorem symbol_tensorMap_scalar_neg {ell : ℝ} {H : Tensor d 1} (he : Elliptic ell (fun _ => H))
    (hs : ∀ i j, H i j = H j i) (n ξ : Point d) (hn : ‖n‖ = 1) (hξ : ‖ξ‖ = 1) (h : inner ℝ n ξ = 0) :
    symbol (tensorMap H) n (-ξ) = symbol (tensorMap H) n ξ := by
  have h1 : scalarForm H (-ξ) (-ξ) = scalarForm H ξ ξ := by
    simp [scalarForm]
  have h2 : scalarForm H n (-ξ) = -scalarForm H n ξ := by
    simp [scalarForm]
  rw [symbol_tensorMap_scalar he hs n ξ hn hξ h,
    symbol_tensorMap_scalar he hs n (-ξ) hn (by rw [norm_neg, hξ]) (by rw [inner_neg_right, h, neg_zero]),
    h1, h2, neg_sq]

end BoundaryLayers
