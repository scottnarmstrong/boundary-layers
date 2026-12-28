/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.ConeSpatial
public import BoundaryLayers.Proofs.Regularity.DenseKinks.SphereWeakTest
import BoundaryLayers.Proofs.Regularity.DenseKinks.OddConeTest
import BoundaryLayers.Proofs.Regularity.DenseKinks.ConeTestIntegration
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.Pairing
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere

/-! Discontinuity from the nonconstant frozen Neumann cone derivative. -/

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Topology NNReal BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {D : ℕ}

local notation "P" => Point (D + 1)
local notation "TPlane" => Point ((D + 1) - 1)

private theorem tangent_pairing_eq
    {H : Tensor (D + 1) 1} {ell : ℝ} (he : Elliptic ell (fun _ => H))
    (hSym : ∀ i j, H i j = H j i)
    (Q : Fin (D + 1) → P →L[ℝ] P →L[ℝ] ℝ)
    (L : P →L[ℝ] Vec (NeumannIndex (D + 1) 1))
    {n : P} (hn : ‖n‖ = 1) (e : TPlane →ₗᵢ[ℝ] P)
    (heRange : LinearMap.range e.toLinearMap = {v | inner ℝ v n = 0})
    {ψ : P → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hs : tsupport ψ ⊆ Metric.ball 0 1 \ {0})
    (hmean : (∫ z in Metric.ball 0 1, ψ (e z)) = 0) :
    (∫ z in Metric.ball 0 1, ∑ i, ∑ j,
        (L (e z) (i, j, 0) + neumannConeComponent H Q n i j (e z)) *
          fderiv ℝ ψ (e z) (tangent n i j)) =
      -(∫ z in Metric.ball 0 1, ψ (e z) * frozenNeumannValue H Q n (e z)) := by
  classical
  let φ (z : TPlane) := ψ (e z)
  let G (i j : Fin (D + 1)) (z : TPlane) :=
    L (e z) (i, j, 0) + neumannConeComponent H Q n i j (e z)
  have heorth (z : TPlane) : inner ℝ n (e z) = 0 := by
    have hh : e z ∈ (LinearMap.range e.toLinearMap : Set P) := LinearMap.mem_range_self e.toLinearMap z
    rw [heRange, mem_ofPred_eq] at hh
    exact (real_inner_comm (e z) n).trans hh
  have hpos (z : TPlane) (hz : z ≠ 0) : 0 < angularDiscriminant H n (e z) :=
    angularDiscriminant_pos_of_tangent he hSym hn
      (fun h => hz (e.injective (h.trans e.map_zero.symm))) (heorth z)
  have hφ : ContDiff ℝ 1 φ := hψ.comp e.contDiff
  have hpre : tsupport φ ⊆ e ⁻¹' tsupport ψ :=
    closure_minimal (fun z hz => subset_tsupport _ hz) ((isClosed_tsupport _).preimage e.continuous)
  have hφs : tsupport φ ⊆ Metric.ball 0 1 \ {0} := by
    intro z hz
    have ht := hs (hpre hz)
    refine ⟨by simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using ht.1, ?_⟩
    intro hz₀
    exact ht.2 (show e z = 0 by rw [show z = 0 from hz₀, map_zero])
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _)
      (fun z hz => Metric.ball_subset_closedBall (hφs hz).1)
  have h0 : 0 ∉ tsupport φ := fun hz => (hφs hz).2 rfl
  have hW (i j : Fin (D + 1)) : ∃ w : TPlane, e w = tangent n i j := by
    have hh : tangent n i j ∈ (LinearMap.range e.toLinearMap : Set P) := by
      rw [heRange, mem_ofPred_eq, real_inner_comm]
      simp [tangent, basis, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
        mul_comm]
    exact hh
  choose W hW using hW
  have hGc (i j : Fin (D + 1)) : ContDiffOn ℝ 1 (G i j) ({0} : Set TPlane)ᶜ := by
    have h1 : ContDiff ℝ 1 (fun z : TPlane => L (e z) (i, j, (0 : Fin 1))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (i, j, (0 : Fin 1))).contDiff.comp (L.contDiff.comp e.contDiff)
    exact h1.contDiffOn.add
      ((neumannConeComponent_contDiffOn Q n i j (s := e '' ({0} : Set TPlane)ᶜ)
        (fun _ ⟨z, hz, h⟩ => h ▸ hpos z hz)).comp e.contDiff.contDiffOn (fun z hz => ⟨z, hz, rfl⟩))
  have hφd (i j : Fin (D + 1)) (z : TPlane) :
      fderiv ℝ φ z (W i j) = fderiv ℝ ψ (e z) (tangent n i j) := by
    have h := ((hψ.differentiable one_ne_zero (e z)).hasFDerivAt.comp z
      e.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℝ φ z = _ at h
    rw [h, comp_apply, LinearIsometry.coe_toContinuousLinearMap, hW]
  let C (i j : Fin (D + 1)) := L (tangent n i j) (i, j, 0)
  let Dcone (i j : Fin (D + 1)) (z : TPlane) :=
    -neumannPrefactor H n i 0 0 *
      ((Q j (tangent n i j) (e z) + Q j (e z) (tangent n i j)) / √(angularDiscriminant H n (e z)) -
        Q j (e z) (e z) * angularDiscriminantSlope H n (e z) (tangent n i j) /
          (2 * √(angularDiscriminant H n (e z)) ^ 3))
  have hGd (i j : Fin (D + 1)) (z : TPlane) (hz : z ≠ 0) :
      fderiv ℝ (G i j) z (W i j) = C i j + Dcone i j z := by
    let w := W i j
    have hline : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
      have h := (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
      change HasDerivAt (fun t : ℝ => z + t • w) (0 + 1 • w) 0 at h
      simpa only [zero_add, one_smul] using h
    have hd := ((hGc i j z hz).contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt one_ne_zero
    have h₁ := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have h₂ := neumannConeComponent_hasDerivAt Q n i j (tangent n i j) (hpos z hz)
    have hlin : HasDerivAt (fun t : ℝ => L (e (z + t • w)) (i, j, 0)) (C i j) 0 := by
      let S := (EuclideanSpace.proj (𝕜 := ℝ) (i, j, (0 : Fin 1))).comp (L.comp e.toContinuousLinearMap)
      have h := S.hasFDerivAt.comp_hasDerivAt 0 hline
      change HasDerivAt (fun t : ℝ => L (e (z + t • w)) (i, j, 0)) (L (e w) (i, j, 0)) 0 at h
      rwa [hW i j] at h
    have h₂' : HasDerivAt (fun t : ℝ => neumannConeComponent H Q n i j (e (z + t • w))) (Dcone i j z) 0 := by
      simpa only [map_add, map_smul, show e w = tangent n i j from hW i j, Dcone] using h₂
    exact h₁.unique (hlin.add h₂')
  have hpair (i j : Fin (D + 1)) := cone_test_integration (hGc i j) hφ hφc h0 (W i j)
  have hleft (i j : Fin (D + 1)) :
      (∫ z, G i j z * fderiv ℝ φ z (W i j)) =
        -(∫ z, fderiv ℝ (G i j) z (W i j) * φ z) := (hpair i j).2.2
  have hh (z : TPlane) : (∑ i, ∑ j, fderiv ℝ (G i j) z (W i j) * φ z) =
      (∑ i, ∑ j, C i j) * φ z + φ z * frozenNeumannValue H Q n (e z) := by
    by_cases hz : z = 0
    · subst z
      simp only [image_eq_zero_of_notMem_tsupport h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    · simp only [hGd _ _ _ hz, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, frozenNeumannValue, Dcone]
      ring
  have hφoutside (z : TPlane) (hz : z ∉ Metric.ball 0 1) : z ∉ tsupport φ :=
    fun h => hz (hφs h).1
  have hmean' : ∫ z, φ z = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => image_eq_zero_of_notMem_tsupport (hφoutside z hz))).symm.trans hmean
  have hf₁ : Integrable (fun z => ∑ i, ∑ j, fderiv ℝ (G i j) z (W i j) * φ z) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hpair i j).2.1
  have hfφ : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hf₂ : Integrable (fun z => φ z * frozenNeumannValue H Q n (e z)) := by
    have h := hf₁.sub (hfφ.const_mul (∑ i, ∑ j, C i j))
    convert h using 1
    funext z
    simp only [Pi.sub_apply, hh]
    ring
  simp_rw [← hφd]
  change (∫ z in Metric.ball 0 1, ∑ i, ∑ j, G i j z * fderiv ℝ φ z (W i j)) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      simp [fderiv_of_notMem_tsupport ℝ (hφoutside z hz)]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      have h := image_eq_zero_of_notMem_tsupport (hφoutside z hz)
      change ψ (e z) = 0 at h
      rw [h, zero_mul])]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hpair i j).1)]
  simp_rw [integral_finsetSum _ (fun j _ => (hpair _ j).1), hleft, Finset.sum_neg_distrib]
  simp_rw [← integral_finsetSum _ (fun j _ => (hpair _ j).2.1)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hpair i j).2.1)]
  simp_rw [hh]
  rw [integral_add (hfφ.const_mul _) hf₂, integral_const_mul, hmean', mul_zero, zero_add]

/-- At a rational normal, a non-even frozen derivative rules out any
continuous representative of the weak Neumann datum. -/
public theorem neumann_discontinuous_at (hD : 1 ≤ D) {Ω : Domain (D + 1)}
    (hball : Ω.interior = Metric.ball 0 1) {k : PhaseMode (D + 1)} (hn : ‖direction k‖ = 1)
    {g v : P → Vec (NeumannIndex (D + 1) 1)} {h : Field (D + 1) 1}
    {C : ℝ≥0} (hv : LipschitzOnWith C v (boundary Ω)) (hvg : ContinuousDatum Ω g v)
    (hh : WeakTangentialDatum Ω g h)
    {H : Tensor (D + 1) 1} {ell : ℝ} (he : Elliptic ell (fun _ => H))
    (hSym : ∀ i j, H i j = H j i)
    (Q : Fin (D + 1) → P →L[ℝ] P →L[ℝ] ℝ)
    {E : P → Vec (NeumannIndex (D + 1) 1)}
    (hcone : ConeExpansion Ω v k (direction k) E)
    (hE : ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → ∀ i j,
      E ω (i, j, 0) = neumannConeComponent H Q (direction k) i j ω)
    {ω : P} (hω : ‖ω‖ = 1) (hωn : inner ℝ (direction k) ω = 0)
    (hne : frozenNeumannValue H Q (direction k) ω ≠ frozenNeumannValue H Q (direction k) (-ω)) :
    ∀ h', h' =ᵐ[surface Ω] h → ¬ ContinuousWithinAt h' (boundary Ω) (direction k) := by
  let p := direction k
  have hd : 2 ≤ D + 1 := by omega
  obtain ⟨hb, hnrm⟩ := KinkBallNormal.proof Ω hd hball
  have hp : p ∈ boundary Ω := by rw [hb, Metric.mem_sphere, dist_zero_right, hn]
  obtain ⟨ρ, M, hρ, hρ₁, _, hgAll⟩ := DomainClassCharts.proof Ω hd
  obtain ⟨e, s, hg, _⟩ := hgAll Ω.interior Ω.normal (BdryError.reference Ω) p hp
  rw [hnrm _ hp] at hg
  have heRange := hg.2.1
  have hperp (z : TPlane) : inner ℝ p (e z) = 0 := by
    have hh : e z ∈ (LinearMap.range e.toLinearMap : Set P) := LinearMap.mem_range_self e.toLinearMap z
    rw [heRange, mem_ofPred_eq] at hh
    exact (real_inner_comm (e z) p).trans hh
  let V (z : TPlane) := frozenNeumannValue H Q p (e z)
  have hV : ContinuousOn V ({0} : Set TPlane)ᶜ := by
    apply (frozenNeumannValue_continuousOn H Q p (s := e '' ({0} : Set TPlane)ᶜ) ?_).comp
      e.continuous.continuousOn (fun z hz => ⟨z, hz, rfl⟩)
    rintro z ⟨x, hx, rfl⟩
    exact angularDiscriminant_pos_of_tangent he hSym hn
      (fun hz => hx (e.injective (hz.trans e.map_zero.symm))) (hperp x)
  have hωr : ω ∈ LinearMap.range e.toLinearMap := by
    change ω ∈ (LinearMap.range e.toLinearMap : Set P)
    rw [heRange, mem_ofPred_eq, real_inner_comm]
    exact hωn
  obtain ⟨w, hw⟩ := hωr
  change e w = ω at hw
  let z₀ := (1 / 2 : ℝ) • w
  have hwn : ‖w‖ = 1 := by rw [← e.norm_map w, hw, hω]
  have hz₀n : ‖z₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), hwn, mul_one]
  have hz₀ : z₀ ≠ 0 := by intro hz; rw [hz, norm_zero] at hz₀n; norm_num at hz₀n
  have hVz : V z₀ ≠ V (-z₀) := by
    dsimp only [V, z₀]
    rw [map_neg, map_smul, hw, ← smul_neg,
      frozenNeumannValue_smul H Q p ω (by norm_num : 0 < (1 / 2 : ℝ)),
      frozenNeumannValue_smul H Q p (-ω) (by norm_num : 0 < (1 / 2 : ℝ))]
    exact hne
  obtain ⟨ψ, hψ, hψs, _, hmean, htest⟩ :=
    exists_odd_cone_test e hV hz₀ (by rw [hz₀n]; norm_num) hVz
  have hψK := hψs.trans (sdiff_subset (s := Metric.ball (0 : P) 1) (t := {0}))
  let φ (r : ℝ) (x : P) := ψ (r⁻¹ • (x - p)) • basis (0 : Fin 1)
  obtain ⟨L, hWeak⟩ := sphere_weak_increment_limit hD hball hn hρ hρ₁ hg hv hcone (hψ.of_le (by simp)) hψK
  have hHom (z : TPlane) (i j : Fin (D + 1)) :
      (‖e z‖ • E (‖e z‖⁻¹ • e z)) (i, j, 0) = neumannConeComponent H Q p i j (e z) := by
    by_cases hz : z = 0
    · subst z
      simp [neumannConeComponent]
    have hez : e z ≠ 0 := fun hh => hz (e.injective (hh.trans e.map_zero.symm))
    let r := ‖e z‖
    let y := r⁻¹ • e z
    have hr : 0 < r := norm_pos_iff.mpr hez
    have hy : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    have hy₀ : inner ℝ p y = 0 := by rw [real_inner_smul_right, hperp, mul_zero]
    have hz' : r • y = e z := smul_inv_smul₀ hr.ne' _
    change (r • E y) (i, j, 0) = _
    rw [PiLp.smul_apply, smul_eq_mul, hE y hy hy₀]
    exact (neumannConeComponent_smul H Q p i j y hr).symm.trans (congrArg _ hz')
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  simp_rw [PiLp.add_apply, hHom] at hWeak
  rw [tangent_pairing_eq he hSym Q L hn e heRange hψ₁ hψs hmean] at hWeak
  have hLim : Tendsto (fun r : ℝ => (r ^ D)⁻¹ * neumannBoundary Ω 0 g (φ r))
      (𝓝[>] 0) (𝓝 (∫ z in Metric.ball 0 1, ψ (e z) * V z)) := by
    simp_rw [φ, sphere_neumann_test_identity hD hball hvg hψ p, mul_neg]
    simpa only [neg_neg, V] using hWeak.neg
  have hLim₀ : Tendsto (fun r : ℝ => (r ^ D)⁻¹ • ∫ x, φ r x ∂surface Ω) (𝓝[>] 0) (𝓝 0) := by
    have hL := sphere_test_mean_limit hD hρ hg hψ.continuous hψK
    rw [hmean] at hL
    simpa only [φ, integral_smul_const, smul_smul, smul_eq_mul, zero_smul] using
      hL.smul_const (basis (0 : Fin 1))
  have hkψ : IsCompact (tsupport ψ) :=
    (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) (hψK.trans Metric.ball_subset_closedBall)
  obtain ⟨Mψ, hMψ⟩ := hkψ.bddAbove_image hψ.continuous.norm.continuousOn
  have hbound (x : P) : ‖ψ x‖ ≤ max Mψ 0 := by
    by_cases hx : x ∈ tsupport ψ
    · exact (hMψ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  have hφ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ContDiff ℝ (⊤ : ℕ∞) (φ r) ∧
      (∀ x ∉ Metric.ball p r, φ r x = 0) ∧ ∀ x, ‖φ r x‖ ≤ max Mψ 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    refine ⟨(hψ.comp ((contDiff_const (c := r⁻¹)).smul (contDiff_id.sub (contDiff_const (c := p))))).smul
      contDiff_const, ?_, ?_⟩
    · intro x hx
      have hnot : r⁻¹ • (x - p) ∉ tsupport ψ := by
        intro h
        have hh := hψK h
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
          inv_mul_lt_iff₀ hr, mul_one] at hh
        exact hx (by rwa [Metric.mem_ball, dist_eq_norm])
      simp [φ, image_eq_zero_of_notMem_tsupport hnot]
    · intro x
      simpa [φ, norm_smul, basis] using hbound (r⁻¹ • (x - p))
  apply weak_discontinuity_of_tests hD hh (le_max_right _ _) _ hφ hLim₀ hLim
  simpa only [mul_comm] using htest

end BoundaryLayers.DenseKinks
