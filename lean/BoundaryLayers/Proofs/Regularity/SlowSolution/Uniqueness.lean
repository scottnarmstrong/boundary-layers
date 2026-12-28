/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.StripEquation
public import BoundaryLayers.Proofs.Regularity.SlowSolution.StripModes
public import BoundaryLayers.Proofs.Regularity.SlowSolution.BoundedMode
import BoundaryLayers.Proofs.Regularity.SlowSolution.Difference
import BoundaryLayers.Proofs.Regularity.SlowSolution.Decay
import BoundaryLayers.Proofs.Regularity.SlowSolution.Modes
import BoundaryLayers.Proofs.Regularity.BallLimit.Layer
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import all BoundaryLayers.Proofs.Regularity.Symbol.Main

/-! Uniqueness for bounded slow solutions. -/

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

private theorem slice_norm_bound {f : Field d m} {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) (k : PhaseMode d) :
    ‖phaseSlice f k‖ ≤ (m : ℝ) * ((torus d).real univ * B) := by
  let := TailAux.torusFinite (d := d)
  have h (α : Fin m) :
      ‖cellCoeff (fun x => (f x α : ℂ)) k‖ ≤ (torus d).real univ * B := by
    unfold cellCoeff average
    rw [← show (∫ _ : Point d, B ∂torus d) = (torus d).real univ * B from integral_const B]
    apply norm_integral_le_of_norm_le (integrable_const B)
    apply ae_of_all
    intro x
    change ‖cellCharacter (-k) x * (f x α : ℂ)‖ ≤ B
    rw [norm_mul, (TorusCharacterCalc.proof d (-k)).2.1, one_mul, Complex.norm_real]
    exact (PiLp.norm_apply_le (f x) α).trans (hb x)
  let V := EuclideanSpace.basisFun (Fin m) ℂ
  calc
    ‖phaseSlice f k‖ = ‖∑ α, (V.repr (phaseSlice f k) α) • V α‖ :=
      congrArg norm (V.sum_repr _).symm
    _ ≤ ∑ α, ‖(V.repr (phaseSlice f k) α) • V α‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, (torus d).real univ * B := Finset.sum_le_sum fun α _ => by
      simpa [V, phaseSlice, norm_smul] using h α
    _ = _ := by simp

private theorem phaseFreq_pos {k : PhaseMode d} (hk : k ≠ 0) {c : ℤ} (hc : c ≠ 0) :
    0 < ‖phaseFreq (c • k)‖ := by
  rw [phaseFreq, lattice_int_smul, norm_smul, norm_smul]
  exact mul_pos (norm_pos_iff.mpr (mul_pos (by norm_num : 0 < (2 : ℝ)) Real.pi_pos).ne')
    (mul_pos (norm_pos_iff.mpr (Int.cast_ne_zero.mpr hc))
      (zero_lt_one.trans_le (Ball.lattice_norm_ge hk)))

public theorem slow_constant_of_zero_boundary {ell : ℝ} {H : Tensor d m}
    (hH : Elliptic ell (fun _ => H)) {k : PhaseMode d} (hk : PrimitiveVector k)
    {e : Point d} (he : ‖e‖ = 1) (hne : inner ℝ (direction k) e = 0)
    {w : Field d m} (hw : SlowSolution H k e w)
    (hz : (∀ x, inner ℝ (direction k) x = 0 → w x = 0) ∨
      (∀ x, inner ℝ (direction k) x = 0 → conormal (fun _ => H) (direction k) w x = 0)) :
    ∃ a, ∀ x, inner ℝ (direction k) x ≤ 0 → w x = a := by
  let n := direction k
  let v := w ∘ phasePoint n e
  let Q := physicalFlux H w ∘ phasePoint n e
  let T := tensorMap H
  let U (c : ℤ) (t : ℝ) := phaseSlice (fun y => v (y, t)) (c • k)
  let P (c : ℤ) (t : ℝ) := phaseSlice (fun y => Q (y, t)) (c • k)
  let Hn (c : ℤ) (t : ℝ) := phaseContract n (P c t)
  obtain ⟨hv, hvp, hQ, hQp, hF, hdiv⟩ := pullback_equation hw hk.1 he hne
  have hn : ‖n‖ = 1 := Ball.direction_unit hk.1
  have hT : PhaseAccretive ell ‖T‖ T := tensorMap_accretive hH
  let K := 2 + ‖T‖ + ell⁻¹
  have hK : 2 ≤ K := by
    dsimp [K]
    linarith [norm_nonneg T, inv_pos.mpr hH.1]
  have hK0 : 0 < K := by linarith
  have hl (ξ : Point d) (hξ : ‖ξ‖ = 1) (horth : inner ℝ n ξ = 0) :
      (oneMode T n ξ).IsLayer K :=
    (RegSymbolProof.isLayer _ _ _ hH.1 hT hn hξ horth hK
      (by dsimp [K]; linarith [inv_pos.mpr hH.1])
      (by dsimp [K]; linarith [norm_nonneg T])).1
  have hUd (c : ℤ) (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (U c) (deriv (U c) t) t := by
    have hh : HasDerivAt (U c) _ t := phaseSlice_hasDerivAt hv (c • k) ht
    rwa [hh.deriv]
  have hPd (c : ℤ) (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (P c) (deriv (P c) t) t := by
    have hh : HasDerivAt (P c) _ t := phaseSlice_hasDerivAt hQ (c • k) ht
    rwa [hh.deriv]
  have hHnd (c : ℤ) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (Hn c) (phaseContract n (deriv (P c) t)) t := by
    let L : PhaseGrad d m →L[ℝ] PhaseVec (Fin m) :=
      (ContinuousLinearMap.adjoint (normalMap n)).restrictScalars ℝ
    have heq : Hn c = L ∘ P c := funext fun s => (BallLimit.adjoint_normalMap n (P c s)).symm
    have hd : phaseContract n (deriv (P c) t) = L (deriv (P c) t) :=
      (BallLimit.adjoint_normalMap n _).symm
    rw [heq, hd]
    exact L.hasFDerivAt.comp_hasDerivAt t (hPd c t ht)
  have hm (c : ℤ) (t : ℝ) (ht : 0 < t) :=
    strip_mode_equations hk.1 e H hv hvp hQ hQp hF hdiv c ht
  obtain ⟨B', hB'⟩ := hw.bounded
  have hb (c : ℤ) (t : ℝ) (ht : 0 ≤ t) :
      ‖U c t‖ ≤ max 1 ((m : ℝ) * ((torus d).real univ * B')) := by
    refine (slice_norm_bound (fun θ => hB' (phasePoint n e (θ, t)) ?_) (c • k)).trans
      (le_max_right _ _)
    change inner ℝ n (slowPoint n e (-inner ℝ n θ, t)) ≤ 0
    rw [normal_slowPoint hn hne]
    exact neg_nonpos.mpr ht
  have hboundary (c : ℤ) : U c 0 = 0 ∨ Hn c 0 = 0 := by
    have hpoint (θ : Point d) : inner ℝ n (phasePoint n e (θ, 0)) = 0 := by
      change inner ℝ n (slowPoint n e (-inner ℝ n θ, 0)) = 0
      rw [normal_slowPoint hn hne, neg_zero]
    rcases hz with hz | hz
    · left
      have hV (θ : Point d) : v (θ, 0) = 0 := hz _ (hpoint θ)
      ext α
      simp [U, hV, phaseSlice, cellCoeff, average]
    · right
      have hslice : TorusSmooth (fun θ => Q (θ, 0)) :=
        TailAux.sliceSmooth hQ hQp le_rfl
      have hh := phaseSlice_normal n hslice (c • k)
      change phaseContract n (phaseSlice (fun θ => Q (θ, 0)) (c • k)) = 0
      rw [← hh]
      have hZ (θ : Point d) :
          (vec fun α : Fin m => ∑ i, n i * Q (θ, 0) (i, α)) = 0 := by
        have heq : (vec fun α : Fin m => ∑ i, n i * Q (θ, 0) (i, α)) =
            conormal (fun _ => H) n w (phasePoint n e (θ, 0)) := by
          ext α
          simp [Q, physicalFlux, conormal, vec, WithLp.ofLp_sum, Finset.sum_apply]
        rw [heq, hz _ (hpoint θ)]
      ext α
      simp [phaseSlice, hZ, cellCoeff, average]
  have hnonzero (c : ℤ) (hc : c ≠ 0) (t : ℝ) (ht : 0 ≤ t) : U c t = 0 := by
    let ξ := slowFreq c e
    let p := ‖phaseFreq (c • k)‖
    have hp : 0 < p := phaseFreq_pos hk.1 hc
    have hξ : ‖ξ‖ = 1 := by
      rcases lt_or_gt_of_ne hc with h | h
      · simp [ξ, slowFreq, Int.sign_eq_neg_one_of_neg h, he]
      · simp [ξ, slowFreq, Int.sign_eq_one_of_pos h, he]
    have hnξ : inner ℝ n ξ = 0 := by
      simp [ξ, slowFreq, real_inner_smul_right, show inner ℝ n e = 0 from hne]
    obtain ⟨A, hA, hdec⟩ := oneMode_dissipative hH.1 hT hn hξ hnξ
    have hA0 : 0 < A := by linarith
    let C := max 1 ((m : ℝ) * ((torus d).real univ * B'))
    have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
    let W (s : ℝ) := (p⁻¹ : ℂ) • deriv (U c) s
    let Z (s : ℝ) := (p⁻¹ : ℂ) • P c s
    let q (s : ℝ) := (p⁻¹ : ℂ) • Hn c s
    have hc' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hpc : (p : ℂ) * (p : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hc'
    have hu (s : ℝ) (hs : 0 < s) : HasDerivAt (U c) ((p : ℂ) • W s) s := by
      simpa only [W, smul_smul, hpc, one_smul] using hUd c s hs.le
    have hq (s : ℝ) (hs : 0 < s) :
        HasDerivAt q ((p : ℂ) • (Complex.I • phaseContract ξ (Z s))) s := by
      have h := (hHnd c s hs.le).const_smul (p⁻¹ : ℂ)
      have hm' : phaseContract n (deriv (P c) s) =
          (p : ℂ) • (Complex.I • phaseContract ξ (P c s)) := (hm c s hs).2
      rw [hm'] at h
      refine h.congr_deriv ?_
      simp only [Z, ← BallLimit.adjoint_normalMap, map_smul, smul_smul]
      congr 1
      ring
    have hZ (s : ℝ) (hs : 0 < s) :
        Z s = T (Complex.I • phaseNormal ξ (U c s) - phaseNormal n (W s)) := by
      have h : P c s = T ((p : ℂ) • (Complex.I • phaseNormal ξ (U c s)) -
          phaseNormal n (deriv (U c) s)) := (hm c s hs).1
      dsimp only [Z]
      rw [h, ← map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hc', one_smul]
      have heq : phaseNormal n (W s) = (p⁻¹ : ℂ) • phaseNormal n (deriv (U c) s) :=
        (normalMap n).map_smul _ _
      rw [heq]
    have huC : ContinuousOn (U c) (Ici 0) :=
      fun s hs => (hUd c s hs).continuousAt.continuousWithinAt
    have hqC : ContinuousOn q (Ici 0) :=
      fun s hs => ((hHnd c s hs).const_smul (p⁻¹ : ℂ)).continuousAt.continuousWithinAt
    have hqc : ContinuousOn (fun s => (U c s, q s)) (Ici 0) := huC.prodMk hqC
    have hz : U c 0 = 0 ∨ q 0 = 0 := (hboundary c).imp id (fun h => by simp [q, h])
    exact bounded_normalized_mode_zero hp hK0 (inv_pos.mpr hA0) hC (hl ξ hξ hnξ)
      (by simpa only [inv_inv] using hdec) hqc hu hq hZ
      (fun s _ => by simp [q, Hn, Z, ← BallLimit.adjoint_normalMap, map_smul]) (hb c) hz t ht
  have hmean (t : ℝ) (ht : 0 ≤ t) : U 0 t = U 0 0 := by
    let o := oneMode T n e
    have hlo : o.IsLayer K := hl e he hne
    have h0 (s : ℝ) (hs : 0 < s) : HasDerivAt (Hn 0) 0 s := by
      have h := hHnd 0 s hs.le
      have hh : phaseContract n (deriv (P 0) s) = 0 := by
        have hd : phaseContract n (deriv (P 0) s) = (‖phaseFreq ((0 : ℤ) • k)‖ : ℂ) •
            (Complex.I • phaseContract (slowFreq 0 e) (P 0 s)) := (hm 0 s hs).2
        simpa only [zero_smul, Ball.phaseFreq_zero, norm_zero, Complex.ofReal_zero] using hd
      rwa [hh] at h
    have hconst (s : ℝ) (hs : 0 < s) : Hn 0 s = Hn 0 1 :=
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
        (fun t ht => (h0 t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (h0 t ht).deriv) hs zero_lt_one
    have hU (s : ℝ) (hs : 0 < s) :
        HasDerivAt (U 0) (-(o.block.inverse (Hn 0 1))) s := by
      have h : P 0 s = T (-(normalMap n (deriv (U 0) s))) := by
        have hf : P 0 s = T ((‖phaseFreq ((0 : ℤ) • k)‖ : ℂ) •
            (Complex.I • phaseNormal (slowFreq 0 e) (U 0 s)) - phaseNormal n (deriv (U 0) s)) :=
          (hm 0 s hs).1
        change P 0 s = T (-phaseNormal n (deriv (U 0) s))
        simpa only [zero_smul, Ball.phaseFreq_zero, norm_zero, Complex.ofReal_zero, zero_sub] using hf
      have hh : Hn 0 s = -(o.block (deriv (U 0) s)) := by
        simp only [Hn, h, ← BallLimit.adjoint_normalMap, map_neg]
        rfl
      obtain ⟨eB, heB⟩ := RegLayer.exists_block_equiv hlo hK0
      have hInv : o.block.inverse (o.block (deriv (U 0) s)) = deriv (U 0) s := by
        rw [← heB, inverse_equiv]
        exact eB.symm_apply_apply _
      have hd : deriv (U 0) s = -(o.block.inverse (Hn 0 1)) := by
        rw [← hconst s hs, hh, map_neg, neg_neg]
        exact hInv.symm
      rw [← hd]
      exact hUd 0 s hs.le
    exact affine_halfline_constant (fun t ht => (hUd 0 t ht).continuousAt.continuousWithinAt)
      hU (hb 0) t ht
  refine ⟨vec fun α => (U 0 0 α).re, fun x hx => ?_⟩
  let t := -inner ℝ n x
  let θ := (-inner ℝ e x) • n
  have hrepr : w x = v (θ, t) := by
    have hh := slowSolution_eq_slice hw hk.1 he hne hx
    rw [hh]
    congr 1
    change slowPoint n e (inner ℝ e x, t) = slowPoint n e (-inner ℝ n θ, t)
    congr 2
    simp [θ, real_inner_smul_right, hn]
  have hPlane (α : Fin m) : PlaneFunction n (fun y => (v (y, t) α : ℂ)) := by
    refine ⟨smooth_complex_component (TailAux.sliceSmooth hv hvp (neg_nonneg.mpr hx)) α, ?_⟩
    intro y z hyz
    change (w (phasePoint n e (y, t)) α : ℂ) = (w (phasePoint n e (z, t)) α : ℂ)
    rw [phasePoint_apply, phasePoint_apply, hyz]
  rw [hrepr]
  ext α
  have hf := scalar_plane_series hk (hPlane α) θ
  have hterm (c : ℤ) : cellCoeff (fun y => (v (y, t) α : ℂ)) (c • k) * cellCharacter (c • k) θ =
      if c = 0 then U 0 0 α else 0 := by
    by_cases hc : c = 0
    · subst c
      change U 0 t α * cellCharacter (0 • k) θ = _
      rw [hmean t (neg_nonneg.mpr hx)]
      simp [cellCharacter, UnitAddTorus.mFourier_zero]
    · change U c t α * _ = _
      rw [hnonzero c hc t (neg_nonneg.mpr hx)]
      simp [hc]
  simp only [hterm] at hf
  exact congrArg Complex.re (hf.unique (hasSum_ite_eq 0 (U 0 0 α)))

end BoundaryLayers.SlowSolutionProof
