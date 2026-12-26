/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.BoundaryAverage
import BoundaryLayers.Proofs.Data.MatrixOrderAndPhaseAverages.Pairing
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LagrangeMultipliers

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

private theorem trace_deriv_normal {d m : ℕ} {Ω : Domain d} {φ : Field d m}
    {p : Point d} (hp : p ∈ boundary Ω) (hφ : ContDiffAt ℝ ∞ φ p)
    (hzero : EqOn φ 0 (boundary Ω)) (v : Point d) :
    fderiv ℝ φ p v = inner ℝ (Ω.normal p) v • fderiv ℝ φ p (Ω.normal p) := by
  obtain ⟨ρ, hρ, hinterior, hregular⟩ := Ω.definingFunction
  obtain ⟨hρp, hn, c, hc, hdρ⟩ := hregular p hp
  let n := Ω.normal p
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, show ‖n‖ = 1 from hn]; norm_num
  have hslope : fderiv ℝ ρ p n = c := by rw [hdρ n, show inner ℝ (Ω.normal p) n = 1 from hnn, mul_one]
  have hnear : ∀ᶠ x in 𝓝 p, fderiv ℝ ρ x n ≠ 0 :=
    ((hρ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.eventually_ne
      (hslope ▸ hc.ne')
  have hlevel : ∀ᶠ x in 𝓝 p, ρ x = ρ p → x ∈ boundary Ω := by
    filter_upwards [hnear] with x hx hxp
    have hxzero := hxp.trans hρp
    have hout : x ∉ Ω.interior := by rw [hinterior]; simp [hxzero]
    change x ∈ closure Ω.interior \ interior Ω.interior
    refine ⟨?_, fun hi => hout (interior_subset hi)⟩
    by_contra hclosure
    have hmin : IsLocalMin ρ x := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show x ∈ (closure Ω.interior)ᶜ from hclosure)] with y hy
      have hy' : y ∉ Ω.interior := fun hi => hy (subset_closure hi)
      rw [hinterior] at hy'
      exact hxzero.trans_le (le_of_not_gt hy')
    exact hx (by rw [hmin.fderiv_eq_zero]; rfl)
  have htangent (w : Point d) (hw : inner ℝ n w = 0) : fderiv ℝ φ p w = 0 := by
    apply PiLp.ext
    intro i
    let L : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
    have hmin : IsLocalMinOn (fun x => L (φ x)) {x | ρ x = ρ p} p := by
      have heq : (fun x => L (φ x)) =ᶠ[𝓝[{x | ρ x = ρ p}] p] fun _ => 0 := by
        filter_upwards [hlevel.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx'
        rw [hzero (hx hx')]
        exact L.map_zero
      rw [heq.isLocalMinOn_iff (show p ∈ {x | ρ x = ρ p} from rfl)]
      exact isLocalMinOn_const
    obtain ⟨a, b, hab, hrel⟩ := (IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (Or.inl hmin))
      (hρ.hasStrictFDerivAt (by simp))
      (L.hasStrictFDerivAt.comp p (hφ.hasStrictFDerivAt (by simp)))
    have hb : b ≠ 0 := by
      intro hb
      have h := DFunLike.congr_fun hrel n
      have hac : a * c = 0 := by simpa [hb, hslope] using h
      exact hab (Prod.mk_eq_zero.mpr ⟨(mul_eq_zero.mp hac).resolve_right hc.ne', hb⟩)
    have h := DFunLike.congr_fun hrel w
    have hbw : b * L (fderiv ℝ φ p w) = 0 := by simpa [hdρ w, hw, n] using h
    exact (mul_eq_zero.mp hbw).resolve_left hb
  have hv : inner ℝ n (project n v) = 0 := by
    rw [project, inner_sub_right, real_inner_smul_right, hnn, mul_one, sub_self]
  have h := htangent _ hv
  rw [project, map_sub, map_smul, sub_eq_zero] at h
  exact h

private theorem contDiffAt_of_smoothNear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F} {x : E}
    (hf : SmoothNear S f) (hx : x ∈ S) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, hU, hSU, h⟩ := hf
  exact h.contDiffAt (hU.mem_nhds (hSU hx))

private theorem cylinder_fderiv_eq {d m : ℕ} {V W : LiftFunction d m}
    (hV : SmoothNear (cylinder d) V) (hW : SmoothNear (cylinder d) W)
    (heq : EqOn V W (cylinder d)) (θ : Point d) :
    fderiv ℝ V (θ, 0) = fderiv ℝ W (θ, 0) := by
  have hdiff : UniqueDiffOn ℝ (cylinder d) := by
    rw [show cylinder d = (univ : Set (Point d)) ×ˢ Ici 0 by ext z; simp [cylinder]]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  have hθ : (θ, (0 : ℝ)) ∈ cylinder d := (le_rfl : (0 : ℝ) ≤ 0)
  have hV' := (contDiffAt_of_smoothNear hV hθ).differentiableAt (by simp)
  have hW' := (contDiffAt_of_smoothNear hW hθ).differentiableAt (by simp)
  rw [← fderivWithin_eq_fderiv (hdiff _ hθ) hV', ← fderivWithin_eq_fderiv (hdiff _ hθ) hW']
  exact fderivWithin_congr' heq hθ

private theorem normalSlope_eq {d m : ℕ} {A : Coeff d m} {χstar : Corrector d m}
    {V W : CylinderCorrector d m} {n : Point d}
    (hV : DirichletLayers A χstar n V) (hW : DirichletLayers A χstar n W) :
    normalSlope χstar V n = normalSlope χstar W n := by
  have hf (k β) (θ : Point d) : fderiv ℝ (V k β) (θ, 0) = fderiv ℝ (W k β) (θ, 0) :=
    cylinder_fderiv_eq (hV.2 k β).1.1.1 (hW.2 k β).1.1.1
      ((hW.2 k β).2 _ (hV.2 k β).1) θ
  funext θ
  simp only [normalSlope, hf]

private theorem adjoint_conormal_sum {d m : ℕ} (H : Tensor d m) (φ : Field d m)
    (p n : Point d) :
    conormal (adjoint (fun _ => H)) n φ p =
      ∑ i, ∑ j, n i • vec ((H j i).transpose.mulVec (fun β => derivCoord j φ p β)) := by
  simp only [conormal, flux, adjoint, ← Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun b : Value m => n i • b) ?_
  apply PiLp.ext
  intro α
  simp only [vec, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]

private theorem adjoint_conormal_zero_trace {d m : ℕ} {Ω : Domain d} (H : Tensor d m)
    {φ : Field d m} {p : Point d} (hp : p ∈ boundary Ω) (hφ : ContDiffAt ℝ ∞ φ p)
    (hzero : EqOn φ 0 (boundary Ω)) :
    conormal (adjoint (fun _ => H)) (Ω.normal p) φ p =
      vec ((normalBlock H (Ω.normal p)).transpose.mulVec
        (fun β => fderiv ℝ φ p (Ω.normal p) β)) := by
  let n := Ω.normal p
  let b := fderiv ℝ φ p n
  have hcoord (j : Fin d) : derivCoord j φ p = n j • b := by
    rw [derivCoord, trace_deriv_normal hp hφ hzero, basis]
    simp [EuclideanSpace.inner_single_right, n, b]
  rw [adjoint_conormal_sum]
  apply PiLp.ext
  intro α
  simp only [hcoord, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, vec,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.transpose_apply, normalBlock, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    dsimp only [n, b]
    ring

private theorem inner_normal_block {m : ℕ} (B : Block m) (g b : Value m) :
    inner ℝ g (vec (B.transpose.mulVec (fun β => b β))) =
      inner ℝ (vec (B.mulVec (fun β => g β))) b := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vec]
  change dotProduct (B.transpose.mulVec (fun β => b β)) (fun β => g β) =
    dotProduct (fun β => b β) (B.mulVec (fun β => g β))
  rw [dotProduct_comm (B.transpose.mulVec _), Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private theorem neumann_pairing_array {d m : ℕ} (Ω : Domain d) (φ : Field d m)
    (p : Point d) (gbar : Point d → Vec (NeumannIndex d m))
    (P : Fin d → Fin d → Value m) (hP : ∀ j k β, P j k β = gbar p (j, k, β)) :
    rateLimitN Ω gbar φ p = ∑ j, ∑ k, inner ℝ (P j k)
      (Ω.normal p j • derivCoord k φ p - Ω.normal p k • derivCoord j φ p) := by
  simp only [rateLimitN, bdryTangentialArray, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, hP, vec, tangent, map_sub, map_smul, derivCoord]

/-- Identify the two torus means and pair with the homogenized adjoint test.
AKMP L1030–1043 and L1593–1607, SZ16 L2313–2331 and L2353–2407, SZ17 L1283–1291.
The Neumann contraction uses the corrected primal prefactor of PROOF §6.4. -/
public theorem RateMeanIdentification.proof : RateMeanIdentification.Stmt := by
  intro d m Ω A H χstar φ hφ
  constructor
  · intro g gbar hdata hzero p hp V hV
    let n := Ω.normal p
    let b := fderiv ℝ φ p n
    obtain ⟨hDet, W, hW, hInt, hbar⟩ := hdata.2 p hp
    obtain ⟨hK, hmean, _, _⟩ := DataDirichletPairing.proof A H χstar W n
      (fun θ => g (p, θ)) b hW hDet hInt
    refine ⟨?_, ?_, ?_⟩
    · simpa only [normalSlope_eq hV hW] using hK
    · simpa only [rateEffectiveD, normalSlope_eq hV hW, hbar] using hmean
    · rw [rateLimitD, adjoint_conormal_zero_trace H hp
        (contDiffAt_of_smoothNear hφ (frontier_subset_closure hp)) hzero]
      exact inner_normal_block (normalBlock H n) (gbar p) b
  · intro g gbar _ hdata hzero p hp V hV
    let n := Ω.normal p
    let X := fun k => derivCoord k φ p
    let G := fun θ => g (p, θ)
    obtain ⟨hDet, W, hW, hInt, hbar⟩ := hdata.2.2 p hp hV.1
    have hslice (k β) : (fun θ => W k β (θ, 0)) = fun θ => V k β (θ, 0) :=
      funext fun θ => (hV.2 k β).2 _ (hW.2 k β).1 (show (θ, (0 : ℝ)) ∈ cylinder d from (le_rfl : (0 : ℝ) ≤ 0))
    have hintegrand : neumannMeanIntegrand χstar W n G = neumannMeanIntegrand χstar V n G := by
      funext k θ
      unfold neumannMeanIntegrand
      congr 1
      funext β
      simp only [show ∀ y, W k β (y, 0) = V k β (y, 0) from congrFun (hslice k β)]
    change ∀ k, Integrable (neumannMeanIntegrand χstar W n G k) (torus d) at hInt
    change ∀ j k β, gbar p (j, k, β) = (neumannPrefactor H n j).mulVec
      (fun γ => average (neumannMeanIntegrand χstar W n G k) γ) β at hbar
    rw [hintegrand] at hInt hbar
    let M := fun k => average (neumannMeanIntegrand χstar V n G k)
    let P := fun j k => vec ((neumannPrefactor H n j).mulVec (fun β => M k β))
    have hP (j k β) : P j k β = gbar p (j, k, β) := (hbar j k β).symm
    have hpair := DataNeumannPairing.proof H n X M hV.1.1 hDet
    have hcontract (k : Fin d) : rateEffectiveN Ω gbar k p = M k := by
      rw [← hpair.1 k]
      apply PiLp.ext
      intro β
      simp only [rateEffectiveN, vec, WithLp.ofLp_toLp]
      change (∑ j, n j * gbar p (j, k, β)) = (∑ j, n j • P j k) β
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, hP]
    refine ⟨hcontract, ?_⟩
    have hcon := hzero p hp
    rw [adjoint_conormal_sum] at hcon
    simp only [hcontract]
    exact (neumann_pairing_array Ω φ p gbar P hP).trans (hpair.2 hcon).symm

end BoundaryLayers
