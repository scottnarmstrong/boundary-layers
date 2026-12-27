/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.LayerNext.Family
public import BoundaryLayers.Proofs.Expansion.LayerNext.Weights
import BoundaryLayers.Proofs.Expansion.Parameters.Cell
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

/-! Limit and remainder of the solutions for all values of the slow variable. Expansion paper, Lemma 6.3 and the
remark after its proof, Section 6.4, Step 2. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerNext

variable {d m : ℕ} {U : Set (Point d)}

private instance : SFinite (torus d) := by unfold torus; infer_instance

private instance : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩

private theorem rapid_slice (hU : IsOpen U) {f : LayerField d m} (hf : Rapid U f) {p : Point d} (hp : p ∈ U) :
    RapidLift fun z => f (p, z) := by
  intro r M
  obtain ⟨B, _, hB⟩ := hf.2 r M
  rw [← slowScale_one] at hB
  exact ⟨B, fun z hz i hi => JetBound.id_iff.1 (jet_slice hU hf.1 hB hp) i hi z hz⟩

private theorem memLp_inv_sq (d : ℕ) :
    MemLp (fun z : Point d × ℝ => ((1 + z.2) ^ 2)⁻¹) 2 (cylinderMeasure d) := by
  have hm : AEStronglyMeasurable (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  have h : MemLp (fun t : ℝ => ((1 + t) ^ 2)⁻¹) 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [memLp_two_iff_integrable_sq hm]
    refine integrable_inv_sq.mono' (hm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : (0 : ℝ) < t := ht
    have h1 : ((1 + t) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have h0 : 0 ≤ ((1 + t) ^ 2)⁻¹ := by positivity
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_left h0 h1
  exact h.comp_snd (torus d)

public theorem lift_data (hU : IsOpen U) {G : Fin d → LayerField d m} (hG : ∀ i, Rapid U (G i))
    (hper : ∀ i, ∀ p ∈ U, ∀ t, Periodic fun y => G i (p, y, t)) {p : Point d} (hp : p ∈ U) :
    LiftFluxData (fun i z => G i (p, z)) ∧ ∀ i, RapidLift fun z => G i (p, z) := by
  refine ⟨fun i => ⟨slice_near (hG i).1 hp, fun t _ => hper i p hp t, fun r => ?_⟩, fun i =>
    rapid_slice hU (hG i) hp⟩
  obtain ⟨B, hB⟩ := rapid_slice hU (hG i) hp r 2
  have hae : ∀ᵐ z ∂cylinderMeasure d, z ∈ cylinder d := by
    have : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))).ae
        (ae_restrict_mem measurableSet_Ioi)
    exact this.mono fun z (hz : 0 < z.2) => le_of_lt hz
  have hc : Continuous (iteratedFDeriv ℝ r fun z => G i (p, z)) :=
    (slice_smooth (hG i).1 hp).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  exact ((memLp_inv_sq d).const_mul B).mono' hc.aestronglyMeasurable (hae.mono fun z hz => hB z hz r le_rfl)

/-- Lemma 6.3 at a fixed value of the slow variable, for all slow derivatives. -/
public theorem point_decay (hF : Expansion.ForcedDecay.Stmt) (d m : ℕ) (ell : ℝ) (hd : 2 ≤ d) (hell : 0 < ell)
    (σ r M : ℕ) : ∃ k : ℕ, ∀ M₀ H : ℝ, 0 ≤ M₀ → 1 ≤ H → ∃ C > 0,
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (ν : Point d) (T : ℝ), ‖ν‖ = 1 → 1 ≤ T → ModeGap H σ ν T →
    ∀ U : Set (Point d), IsOpen U → ∀ (G : Fin d → LayerField d m) (W : LayerField d m), Family A ν U G W →
    ∀ lam K : ℝ, 0 ≤ K →
    (∀ i, JetBound (slowScale d (Point d × ℝ) lam) k (depthSet U) (fun z => K * srcWeight T M z.2.2) (G i)) →
    ∀ w : List (Fin d), w.length ≤ r → ∀ p ∈ U, ∃ β : Field d m, TorusSmooth β ∧ IsFree ν β ∧
      (∀ θ, Tendsto (fun t : ℝ => word (w.map (slow lam)) W (p, θ - t • ν, t)) atTop (𝓝 (β θ))) ∧
      JetBound (ContinuousLinearMap.id ℝ _) r (cylinder d) (fun z => C * (K * T) * layerWeight T M z.2)
        (fun z => word (w.map (slow lam)) W (p, z) - β (z.1 + z.2 • ν)) := by
  obtain ⟨k, hk⟩ := hF (d := d) (m := m) ell hd hell σ r M
  obtain ⟨c, hc, hmom⟩ := src_moment
  refine ⟨k + r, fun M₀ H hM₀ hH => ?_⟩
  obtain ⟨C, hC, hest⟩ := hk M₀ H hM₀ hH
  set c₁ : ℝ := d * (k + 1) * c with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨C * (c₁ + 1), by positivity, ?_⟩
  intro A hE hA hAb ν T hν hT hgap U hU G W hW lam K hK hG w hw p hp
  have hT0 : 0 < T := by linarith
  have hGw : ∀ i, Rapid U (word (w.map (slow lam)) (G i)) := fun i => (hW.rapid i).word hU _
  obtain ⟨hdata, hrapid⟩ := lift_data hU hGw (fun i => periodic_word hU (hW.periodic i) _) hp
  have hjet : ∀ i, JetBound (ContinuousLinearMap.id ℝ _) k (cylinder d) (fun z => K * srcWeight T M z.2)
      fun z => word (w.map (slow lam)) (G i) (p, z) := fun i =>
    jet_slice hU (hGw i).1 (jet_slow_word hU (hW.rapid i).1 w ((hG i).of_le (by omega))) hp
  obtain ⟨β, hβ, hfree, -, hlim, hβj⟩ := hest A hE hA (fun j hj => hAb j (by omega)) ν T hν hT hgap
    (fun i z => word (w.map (slow lam)) (G i) (p, z)) (fun z => word (w.map (slow lam)) W (p, z))
    (c₁ * (K * T)) hdata hrapid (hW.solution lam w p hp) fun a ha => by
      obtain ⟨hint, hb⟩ := hmom T hT M a ha
      refine (momentNorm_le_profile (measurable_src T M a) (by positivity) hK hint hb a k
        fun i j hj z hz => ?_).trans (le_of_eq ?_)
      · have hz : 0 ≤ z.2 := hz
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hz a)]
        refine (mul_le_mul_of_nonneg_left (JetBound.id_iff.1 (hjet i) j hj z hz) (pow_nonneg hz a)).trans
          (le_of_eq (by ring))
      · have e : T ^ ((a : ℝ) + 1 / 2) = T ^ ((a : ℝ) - 1 / 2) * T := by
          rw [← Real.rpow_add_one hT0.ne']
          congr 1
          ring
        rw [e, hc₁]
        ring
  refine ⟨β, hβ, hfree, hlim, hβj.mono fun z hz => ?_⟩
  have hw0 := (weight_pos hT M (show 0 ≤ z.2 from hz)).le
  have h1 : c₁ * (K * T) ≤ (c₁ + 1) * (K * T) := by
    have : 0 ≤ K * T := by positivity
    nlinarith
  calc C * (c₁ * (K * T)) * layerWeight T M z.2 ≤ C * ((c₁ + 1) * (K * T)) * layerWeight T M z.2 := by gcongr
    _ = C * (c₁ + 1) * (K * T) * layerWeight T M z.2 := by ring

/-! ## Rapid decay of the gradient -/

/-- A free function does not change in the directions orthogonal to `ν`. -/
public theorem fderiv_free {ν : Point d} {β : Field d m} (hβ : IsFree ν β) (hd : Differentiable ℝ β)
    (x v : Point d) (hv : inner ℝ ν v = 0) : fderiv ℝ β x v = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasDerivAt (fun s : ℝ => β (x + s • v)) (fderiv ℝ β x v) 0 := by
    have h3 : HasFDerivAt β (fderiv ℝ β x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hd x).hasFDerivAt
    exact h3.comp_hasDerivAt 0 h1
  have h4 : (fun s : ℝ => β (x + s • v)) = fun _ => β x :=
    funext fun s => hβ x (s • v) (by rw [inner_smul_right, hv, mul_zero])
  rw [h4] at h2
  exact h2.unique (hasDerivAt_const _ _)

public theorem inner_basis (ν : Point d) (i : Fin d) : inner ℝ ν (basis i) = ν i := by
  simp [basis, EuclideanSpace.inner_single_right]

public theorem norm_dir_le {ν : Point d} (hν : ‖ν‖ = 1) (i : Fin d) :
    ‖((basis i, -ν i) : Point d × ℝ)‖ ≤ 1 := by
  refine norm_prod_le_iff.2 ⟨(norm_basis i).le, ?_⟩
  rw [norm_neg, ← hν]
  exact PiLp.norm_apply_le ν i

public theorem phaseD_free {ν : Point d} (hν : ‖ν‖ = 1) {β : Field d m} (hβ : IsFree ν β)
    (hd : Differentiable ℝ β) (i : Fin d) (z : Point d × ℝ) :
    HasFDerivAt (fun z : Point d × ℝ => β (z.1 + z.2 • ν)) (fderiv ℝ (fun z : Point d × ℝ => β (z.1 + z.2 • ν)) z) z ∧
      fderiv ℝ (fun z : Point d × ℝ => β (z.1 + z.2 • ν)) z (basis i, -ν i) = 0 := by
  let S : Point d × ℝ →L[ℝ] Point d :=
    ContinuousLinearMap.fst ℝ (Point d) ℝ + (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight ν
  have h1 : HasFDerivAt (fun z : Point d × ℝ => β (z.1 + z.2 • ν)) ((fderiv ℝ β (S z)).comp S) z :=
    (hd (S z)).hasFDerivAt.comp z S.hasFDerivAt
  refine ⟨h1.differentiableAt.hasFDerivAt, ?_⟩
  rw [h1.fderiv]
  change fderiv ℝ β (S z) (basis i + (-ν i) • ν) = 0
  refine fderiv_free hβ hd _ _ ?_
  rw [inner_add_right, inner_smul_right, inner_basis, real_inner_self_eq_norm_sq, hν]
  ring

public theorem frozenD_slice {ν : Point d} (hU : IsOpen U) {f : LayerField d m} (hf : ContDiffOn ℝ ∞ f (slab U))
    {p : Point d} (hp : p ∈ U) (i : Fin d) (z : Point d × ℝ) :
    frozenD ν i f (p, z) = phaseD ν i (fun z => f (p, z)) z := by
  have hd : DifferentiableAt ℝ f (p, z) :=
    (hf.contDiffAt ((isOpen_slab hU).mem_nhds (mem_slab.2 hp))).differentiableAt (by simp)
  have h1 := (hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) p z)).fderiv
  unfold phaseD frozenD
  change _ = fderiv ℝ (f ∘ fun z => (p, z)) z _
  rw [h1]
  simp

/-- The gradient of the solutions decays faster than every power, uniformly in the slow variable. -/
public theorem rapid_gradient (hF : Expansion.ForcedDecay.Stmt) {ell : ℝ} (hd : 2 ≤ d) {A : Coeff d m}
    (hE : Elliptic ell A) (hA : SmoothCoefficients A) {σ : ℕ} {H : ℝ} (hH : 1 ≤ H) {ν : Point d} {T : ℝ}
    (hν : ‖ν‖ = 1) (hT : 1 ≤ T) (hgap : ModeGap H σ ν T) (hU : IsOpen U) {G : Fin d → LayerField d m}
    {W : LayerField d m} (hW : Family A ν U G W) (i : Fin d) : Rapid U (frozenD ν i W) := by
  have hO := isOpen_slab hU
  refine rapid_of_bounds (contDiffOn_dir hO hW.smooth _) fun r M => ?_
  obtain ⟨k, hk⟩ := point_decay hF d m ell hd hE.1 σ (r + 1) M
  obtain ⟨M₀, hM₀, hAb⟩ := Parameters.coefficient_bound A hA k
  obtain ⟨C, hC, hest⟩ := hk M₀ H hM₀ hH
  choose B hB0 hB using fun j => (hW.rapid j).2 k (M + 4)
  set K := ∑ j, B j with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => hB0 j
  have hG : ∀ j, JetBound (slowScale d (Point d × ℝ) 1) k (depthSet U)
      (fun z => K * srcWeight T M z.2.2) (G j) := by
    intro j
    rw [slowScale_one]
    refine (hB j).mono fun z hz => ?_
    have hz2 : 0 ≤ z.2.2 := hz.2
    exact mul_le_mul (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ j))
      ((inv_pow_le_weight hT (M + 4) hz2).trans (weight_le_src hT M hz2)) (by positivity) hK0
  have hj := jet_of_slow hU (contDiffOn_dir hO hW.smooth ((0, basis i, -ν i) : Point d × Point d × ℝ)) 1 r
    (B := fun z => C * (K * T) * layerWeight T M z.2.2) fun w hw p hp => by
      obtain ⟨β, hβ, hfree, -, hβj⟩ := hest A hE hA hAb ν T hν hT hgap U hU G W hW 1 K hK0 hG w (by omega) p hp
      have hWw := contDiffOn_word hO hW.smooth (w.map (slow 1))
      have hβd : Differentiable ℝ β := hβ.1.differentiable (by simp)
      have hβs : ContDiff ℝ ∞ fun z : Point d × ℝ => β (z.1 + z.2 • ν) := hβ.1.comp (by fun_prop)
      have h1 := hβj.fderiv_apply
        ⟨univ, isOpen_univ, subset_univ _, ((slice_smooth hWw hp).sub hβs).contDiffOn⟩ (basis i, -ν i)
      have h2 : (fun z => fderiv ℝ (fun z => word (w.map (slow 1)) W (p, z) - β (z.1 + z.2 • ν)) z
            (ContinuousLinearMap.id ℝ (Point d × ℝ) (basis i, -ν i))) =
          fun z => word (w.map (slow 1)) (fun z => fderiv ℝ W z (0, basis i, -ν i)) (p, z) := by
        funext z
        rw [word_dir hO hW.smooth _ _ (mem_slab.2 hp : (p, z) ∈ slab U)]
        obtain ⟨h3, h4⟩ := phaseD_free hν hfree hβd i z
        have h5 := (((slice_smooth hWw hp).differentiable (by simp)) z).hasFDerivAt
        rw [(h5.fun_sub h3).fderiv]
        change fderiv ℝ (fun z => word (w.map (slow 1)) W (p, z)) z (basis i, -ν i) -
          fderiv ℝ (fun z : Point d × ℝ => β (z.1 + z.2 • ν)) z (basis i, -ν i) = _
        rw [h4, sub_zero]
        exact (frozenD_slice hU hWw hp i z).symm
      rw [h2] at h1
      refine h1.mono fun z hz => ?_
      have h0 : 0 ≤ C * (K * T) * layerWeight T M z.2 :=
        mul_nonneg (by positivity) (weight_pos hT M (show 0 ≤ z.2 from hz)).le
      exact mul_le_of_le_one_left h0 (norm_dir_le hν i)
  rw [slowScale_one] at hj
  refine ⟨(JetBound.basisConstant (allBasis d) * (1 + Fintype.card (Fin d))) ^ r * (C * (K * T) * T ^ M),
    hj.mono fun z hz => ?_⟩
  have h0 : 0 ≤ JetBound.basisConstant (allBasis d) := zero_le_one.trans (JetBound.one_le_basisConstant _)
  have hz2 : 0 ≤ z.2.2 := hz.2
  rw [mul_assoc _ (C * (K * T) * T ^ M), mul_assoc (C * (K * T))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weight_le_inv_pow hT M hz2) (by positivity))
    (by positivity)

/-! ## The remainder and the limit -/

public theorem sum_dir {ν : Point d} (hν : ‖ν‖ = 1) :
    ∑ i, ν i • ((0, basis i, -ν i) : Point d × Point d × ℝ) = -depthDir ν := by
  have h2 : ∑ i, ν i • (basis i : Point d) = ν := by
    ext j
    simp [basis, Pi.single_apply]
  have h3 : ∑ i, ν i * ν i = 1 := by
    have h4 := EuclideanSpace.real_norm_sq_eq ν
    rw [hν] at h4
    simp only [← sq]
    linarith
  refine Prod.ext (by simp [Prod.fst_sum, depthDir]) (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum, Prod.snd_sum, depthDir, h2]
  · simp [Prod.snd_sum, depthDir, h3]

/-- The solution is the sum of a rapidly decaying function and of a function of `p` and `y + tν`. -/
public theorem splitting {ν : Point d} (hν : ‖ν‖ = 1) (hU : IsOpen U) {W : LayerField d m}
    (hW : ContDiffOn ℝ ∞ W (slab U)) (hper : ∀ p ∈ U, ∀ t, Periodic fun y => W (p, y, t))
    (hzero : ∀ p ∈ U, ∀ y, W (p, y, 0) = 0) (hgrad : ∀ i, Rapid U (frozenD ν i W)) :
    ∃ (Z : LayerField d m) (b : Point d × Point d → Value m), Rapid U Z ∧
      ContDiffOn ℝ ∞ b (U ×ˢ univ) ∧ (∀ p ∈ U, Periodic fun y => b (p, y)) ∧
      (∀ z ∈ slab U, W z = Z z + b (z.1, z.2.1 + z.2.2 • ν)) ∧ ∀ x, b x = -Z (x.1, x.2, 0) := by
  have hO := isOpen_slab hU
  let E : LayerField d m := fun z => ∑ i, ν i • frozenD ν i W z
  have hE : Rapid U E := Rapid.sum hU fun i => (hgrad i).clm hU (ν i • ContinuousLinearMap.id ℝ (Value m))
  have hEW : ∀ z, E z = -fderiv ℝ W z (depthDir ν) := by
    intro z
    change ∑ i, ν i • fderiv ℝ W z (0, basis i, -ν i) = _
    rw [← map_neg, ← sum_dir hν, map_sum]
    simp only [map_smul]
  let Z : LayerField d m := tailInt (depthDir ν) E
  have hZ : Rapid U Z := hE.tailInt hU ν
  have hZd : ∀ z ∈ slab U, fderiv ℝ Z z (depthDir ν) = fderiv ℝ W z (depthDir ν) := by
    intro z hz
    rw [fderiv_tailInt hO hE.1 (hE.tailBounded hU ν) hz (hE.tendsto hU ν hz), hEW, neg_neg]
  have hline : ∀ z ∈ slab U, ∀ u : ℝ, W (z + u • depthDir ν) - Z (z + u • depthDir ν) = W z - Z z := by
    intro z hz u
    have hzu : ∀ u : ℝ, z + u • depthDir ν ∈ slab U := fun u => by
      rw [add_smul_depthDir]
      exact mem_slab.2 (mem_slab.1 hz)
    have hder : ∀ u : ℝ, HasDerivAt (fun u : ℝ => W (z + u • depthDir ν) - Z (z + u • depthDir ν)) 0 u := by
      intro u
      have h1 : HasDerivAt (fun u : ℝ => z + u • depthDir ν) (depthDir ν) u := by
        simpa using ((hasDerivAt_id u).smul_const (depthDir ν)).const_add z
      have h2 := (((hW.contDiffAt (hO.mem_nhds (hzu u))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt u h1).sub
        (((hZ.1.contDiffAt (hO.mem_nhds (hzu u))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u h1)
      rw [hZd _ (hzu u), sub_self] at h2
      exact h2
    have := is_const_of_deriv_eq_zero (fun u => (hder u).differentiableAt) (fun u => (hder u).deriv) u 0
    simpa using this
  have hEper : ∀ p ∈ U, ∀ t, Periodic fun y => E (p, y, t) := fun p hp t y c =>
    Finset.sum_congr rfl fun i _ => congrArg (ν i • ·) (periodic_dir hU hper _ p hp t y c)
  refine ⟨Z, fun x => -Z (x.1, x.2, 0), hZ, ?_, fun p hp y c => ?_, fun z hz => ?_, fun _ => rfl⟩
  · refine ContDiffOn.neg (hZ.1.comp (t := slab U) (f := fun x : Point d × Point d => (x.1, x.2, (0 : ℝ)))
      (by fun_prop) fun x hx => mem_slab.2 hx.1)
  · change -(∫ u in Ioi (0 : ℝ), E ((p, y + lattice c, 0) + u • depthDir ν)) =
      -(∫ u in Ioi (0 : ℝ), E ((p, y, 0) + u • depthDir ν))
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [add_smul_depthDir]
    have := hEper p hp (0 + u) (y - u • ν) c
    rw [add_sub_right_comm]
    exact this
  · have h1 := hline z hz (-z.2.2)
    rw [add_smul_depthDir] at h1
    simp only [neg_smul, sub_neg_eq_add, add_neg_cancel] at h1
    rw [hzero _ (mem_slab.1 hz), zero_sub] at h1
    change W z = Z z + -Z (z.1, z.2.1 + z.2.2 • ν, 0)
    rw [h1]
    abel

/-- Bounds for the remainder with all slow derivatives, and the limit is free. -/
public theorem value_bound (hF : Expansion.ForcedDecay.Stmt) (d m : ℕ) (ell : ℝ) (hd : 2 ≤ d) (hell : 0 < ell)
    (σ r M : ℕ) : ∃ k : ℕ, ∀ M₀ H : ℝ, 0 ≤ M₀ → 1 ≤ H → ∃ C > 0,
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (ν : Point d) (T : ℝ), ‖ν‖ = 1 → 1 ≤ T → ModeGap H σ ν T →
    ∀ U : Set (Point d), IsOpen U → ∀ (G : Fin d → LayerField d m) (W : LayerField d m), Family A ν U G W →
    ∀ (Z : LayerField d m) (b : Point d × Point d → Value m), Rapid U Z → ContDiffOn ℝ ∞ b (U ×ˢ univ) →
      (∀ z ∈ slab U, W z = Z z + b (z.1, z.2.1 + z.2.2 • ν)) →
    ∀ lam K : ℝ, 0 ≤ K →
    (∀ i, JetBound (slowScale d (Point d × ℝ) lam) k (depthSet U) (fun z => K * srcWeight T M z.2.2) (G i)) →
      JetBound (slowScale d (Point d × ℝ) lam) r (depthSet U) (fun z => C * (K * T) * layerWeight T M z.2.2) Z ∧
      ∀ p ∈ U, IsFree ν fun y => b (p, y) := by
  obtain ⟨k, hk⟩ := point_decay hF d m ell hd hell σ r M
  refine ⟨k, fun M₀ H hM₀ hH => ?_⟩
  obtain ⟨C, hC, hest⟩ := hk M₀ H hM₀ hH
  set Kd := (JetBound.basisConstant (allBasis d) * (1 + Fintype.card (Fin d))) ^ r with hKd
  have hKd0 : 0 < Kd := by
    have h0 : 0 < JetBound.basisConstant (allBasis d) := zero_lt_one.trans_le (JetBound.one_le_basisConstant _)
    positivity
  refine ⟨Kd * C, by positivity, ?_⟩
  intro A hE hA hAb ν T hν hT hgap U hU G W hW Z b hZ hb hsplit lam K hK hG
  have hO := isOpen_slab hU
  have hOb : IsOpen (U ×ˢ (univ : Set (Point d))) := hU.prod isOpen_univ
  let S : Point d × Point d × ℝ →L[ℝ] Point d × Point d :=
    (ContinuousLinearMap.fst ℝ (Point d) (Point d × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ (Point d) ℝ + (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight ν).comp
        (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ)))
  have hS : ∀ z, S z = (z.1, z.2.1 + z.2.2 • ν) := fun _ => rfl
  have hSO : S ⁻¹' (U ×ˢ univ) = slab U := by
    ext z
    simp [hS, mem_slab]
  -- the decomposition of all slow derivatives
  have hwd : ∀ w : List (Fin d), ∃ bw : Point d × Point d → Value m,
      ∀ z ∈ slab U, word (w.map (slow lam)) W z = word (w.map (slow lam)) Z z + bw (S z) := by
    intro w
    refine ⟨word ((w.map (slow lam)).map S) b, fun z hz => ?_⟩
    have hbS : ContDiffOn ℝ ∞ (fun z => b (S z)) (slab U) :=
      hb.comp S.contDiff.contDiffOn fun z hz => by rwa [← hSO] at hz
    rw [word_congr hO (g := fun z => Z z + b (S z)) (fun z hz => hsplit z hz) _ hz,
      word_add hO hZ.1 hbS _ hz]
    have h1 := word_comp hOb hb S (w.map (slow lam)) (by rwa [← hSO] at hz : z ∈ S ⁻¹' (U ×ˢ univ))
    simp only at h1 ⊢
    rw [h1]
  -- the limit
  have hlimit : ∀ w : List (Fin d), w.length ≤ r → ∀ p ∈ U, ∃ β : Field d m, IsFree ν β ∧
      (∀ z, word (w.map (slow lam)) W (p, z) - β (z.1 + z.2 • ν) = word (w.map (slow lam)) Z (p, z)) ∧
      JetBound (ContinuousLinearMap.id ℝ _) r (cylinder d) (fun z => C * (K * T) * layerWeight T M z.2)
        fun z => word (w.map (slow lam)) Z (p, z) := by
    intro w hw p hp
    obtain ⟨β, -, hfree, hlim, hj⟩ := hest A hE hA hAb ν T hν hT hgap U hU G W hW lam K hK hG w hw p hp
    obtain ⟨bw, hbw⟩ := hwd w
    have hβ : ∀ θ, β θ = bw (p, θ) := by
      intro θ
      have hz : ((p, θ, (0 : ℝ)) : Point d × Point d × ℝ) ∈ slab U := mem_slab.2 hp
      have h1 := ((hZ.word hU (w.map (slow lam))).tendsto hU ν hz).add_const (bw (p, θ))
      rw [zero_add] at h1
      refine tendsto_nhds_unique (hlim θ) (h1.congr fun t => ?_)
      rw [add_smul_depthDir]
      simp only [zero_add]
      rw [hbw _ (mem_slab.2 hp), hS]
      simp
    have he : ∀ z, word (w.map (slow lam)) W (p, z) - β (z.1 + z.2 • ν) = word (w.map (slow lam)) Z (p, z) := by
      intro z
      rw [hbw _ (mem_slab.2 hp), hS, hβ]
      simp
    refine ⟨β, hfree, he, ?_⟩
    simpa only [he] using hj
  constructor
  · refine (jet_of_slow hU hZ.1 lam r (B := fun z => C * (K * T) * layerWeight T M z.2.2)
      fun w hw p hp => ?_).mono fun z _ => le_of_eq (by rw [hKd]; ring)
    obtain ⟨-, -, -, hj⟩ := hlimit w hw p hp
    exact hj
  · intro p hp
    obtain ⟨β, hfree, he, -⟩ := hlimit [] (Nat.zero_le _) p hp
    have hβ : ∀ θ, β θ = b (p, θ) := by
      intro θ
      have h1 := he (θ, 0)
      simp only [List.map_nil, word_nil, zero_smul, add_zero] at h1
      have h2 := hsplit (p, θ, 0) (mem_slab.2 hp)
      simp only [zero_smul, add_zero] at h2
      rw [h2] at h1
      rw [add_sub_assoc] at h1
      exact (sub_eq_zero.1 (add_eq_left.1 h1)).symm
    intro y v hv
    change b (p, y + v) = b (p, y)
    rw [← hβ, ← hβ]
    exact hfree y v hv

end BoundaryLayers.LayerNext
